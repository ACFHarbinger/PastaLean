import PastaLean.PyVerify.Refute.Coverage

/-!
# The instrumented program

A copy of the definitions a property reaches (the translated program, `PastaLean.User`, and the
libraries it calls, `Libraries`) with a probe on every decision: the `Decidable` instance of each
`if`/`dite`/`decide` becomes `covDec id dist inst`, and each Bool comparison `a == b` becomes
`covBool id dist (a == b)`. Probes return the decision unchanged, so the copy computes what the
original computes; it also reports which branches ran and how close each came to flipping.

A definition is copied only when its copy compiles on its own: recursive definitions (compiled from
equations the environment does not keep), matchers, and `implemented_by`/`extern` definitions are
called as they are.
-/

namespace PastaLean.Refute

open Lean Meta

structure InstrState where
  done : Std.HashMap Name Name := {}
  /-- Copies named but not yet built: original, copy, the code to instrument. -/
  queue : Array (Name × Name × DefinitionVal) := #[]
  nextId : Nat := 0
  budget : Nat := 400

abbrev InstrM := StateRefT InstrState MetaM

/-- Copies get a fresh suffix per instrumentation, so repeated runs in one environment do not clash. -/
initialize instrRound : IO.Ref Nat ← IO.mkRef 0

def scalarKind? (α : Expr) : Option Name :=
  match α.constName? with
  | some n => if [``Int, ``Nat, ``String, ``Char, ``Float].contains n then some n else none
  | none => none

/-- `distEq*` / `distLt*` for operands of a scalar type, or `none`. -/
def cmpDist? (rel : Name) (α a b : Expr) : Option Expr :=
  let int (x : Expr) : Expr := if α.isConstOf ``Nat then mkApp (mkConst ``Int.ofNat) x else x
  match scalarKind? α, rel with
  | some ``String, ``Eq => some (mkApp2 (mkConst ``distEqStr) a b)
  | some ``Float, r =>
      if r == ``Eq then some (mkApp2 (mkConst ``distEqFloat) a b)
      else if r == ``LT.lt then some (mkApp2 (mkConst ``distLtFloat) a b)
      else if r == ``LE.le then some (mkApp2 (mkConst ``distLeFloat) a b)
      else none
  | some ``Char, ``Eq => some (mkApp2 (mkConst ``distEqChar) a b)
  | some ``Int, r | some ``Nat, r =>
      if r == ``Eq then some (mkApp2 (mkConst ``distEqInt) (int a) (int b))
      else if r == ``LT.lt then some (mkApp2 (mkConst ``distLtInt) (int a) (int b))
      else if r == ``LE.le then some (mkApp2 (mkConst ``distLeInt) (int a) (int b))
      else none
  | _, _ => none

def ofNatInt (n : Expr) : Expr := mkApp (mkConst ``Int.ofNat) n

/-- `(dividend, modulus)` of a `%` / `pyMod` application, or `none`. -/
def modOperands? (e : Expr) : Option (Expr × Expr) :=
  let args := e.getAppArgs
  match e.getAppFn.constName? with
  | some ``PastaLean.pyMod => if args.size == 2 then some (args[0]!, args[1]!) else none
  | some ``PastaLean.PyModulo.hMod =>
      if args.size == 5 then some (args[3]!, args[4]!) else none
  | some ``Int.emod | some ``Int.tmod =>
      if args.size == 2 then some (args[0]!, args[1]!) else none
  | _ => none

/-- Distance for `a % m == target` (either side of the equality). -/
def modDist? (a b : Expr) : Option Expr :=
  match modOperands? a, modOperands? b with
  | some (x, m), _ => some (mkApp3 (mkConst ``distModEq) x m b)
  | none, some (x, m) => some (mkApp3 (mkConst ``distModEq) x m a)
  | none, none => none

/-- Distances from a `Decidable` instance (`Int.decLe a b`, `Nat.decLe n m`) when the Prop has
unfolded (`Int.le` is `NonNeg (b - a)`). -/
def instDist? (inst : Expr) : Option Expr :=
  let args := inst.getAppArgs
  match inst.getAppFn.constName? with
  | some ``Int.decLe => if args.size == 2 then some (mkApp2 (mkConst ``distLeInt) args[0]! args[1]!) else none
  | some ``Int.decLt => if args.size == 2 then some (mkApp2 (mkConst ``distLtInt) args[0]! args[1]!) else none
  | some ``Nat.decLe =>
      if args.size == 2 then some (mkApp2 (mkConst ``distLeInt) (ofNatInt args[0]!) (ofNatInt args[1]!)) else none
  | some ``Nat.decLt =>
      if args.size == 2 then some (mkApp2 (mkConst ``distLtInt) (ofNatInt args[0]!) (ofNatInt args[1]!)) else none
  | some ``Int.decNonneg =>
      if args.size == 1 then some (mkApp2 (mkConst ``distLeInt) (toExpr (0 : Int)) args[0]!) else none
  | _ => none

/-- `x in` a `Std.HashMap` / `PySet` / `List` of ints or strings. -/
def containsDist? (α c x : Expr) : Option Expr :=
  if α.isAppOfArity ``List 1 then
    let τ := α.appArg!
    if τ.isConstOf ``Int then some (mkApp2 (mkConst ``distInListInt) c x)
    else if τ.isConstOf ``String then some (mkApp2 (mkConst ``distInListStr) c x)
    else none
  else if α.isAppOf ``Std.HashMap then
    let ks := α.getAppArgs
    -- `HashMap α β [BEq α] [Hashable α]`: args[0] is the key type, args[1] the value type
    if ks.size ≥ 2 && ks[0]!.isConstOf ``Int && (ks[1]!.isConst || ks[1]!.isApp) then
      some (mkApp3 (mkConst ``distInHashMapInt) ks[1]! c x)
    else if ks.size ≥ 2 && ks[0]!.isConstOf ``String && (ks[1]!.isConst || ks[1]!.isApp) then
      some (mkApp3 (mkConst ``distInHashMapStr) ks[1]! c x)
    else none
  else if α.isAppOf ``PastaLean.PySet then
    let τ := α.appArg!
    if τ.isConstOf ``Int then some (mkApp2 (mkConst ``distInSetInt) c x)
    else if τ.isConstOf ``String then some (mkApp2 (mkConst ``distInSetStr) c x)
    else none
  else none

mutual

/-- Distances of the proposition `p` (decided by `inst`). -/
partial def propDist (p inst : Expr) : Expr :=
  let generic := (instDist? inst).getD (mkApp (mkConst ``distBool) (mkApp2 (mkConst ``decide) p inst))
  let args := p.getAppArgs
  match p.getAppFn.constName? with
  | some ``Eq =>
      if args.size == 3 && args[0]!.isConstOf ``Bool && args[2]!.isConstOf ``Bool.true then boolDist args[1]!
      else if args.size == 3 && args[0]!.isConstOf ``Bool && args[2]!.isConstOf ``Bool.false then
        mkApp (mkConst ``distNot) (boolDist args[1]!)
      else if args.size == 3 then
        (modDist? args[1]! args[2]!).getD ((cmpDist? ``Eq args[0]! args[1]! args[2]!).getD generic)
      else generic
  | some ``Ne =>
      if args.size == 3 then
        ((modDist? args[1]! args[2]! <|> cmpDist? ``Eq args[0]! args[1]! args[2]!).map
          (mkApp (mkConst ``distNot))).getD generic
      else generic
  | some ``LT.lt => if args.size == 4 then (cmpDist? ``LT.lt args[0]! args[2]! args[3]!).getD generic else generic
  | some ``LE.le => if args.size == 4 then (cmpDist? ``LE.le args[0]! args[2]! args[3]!).getD generic else generic
  | some ``GT.gt => if args.size == 4 then (cmpDist? ``LT.lt args[0]! args[3]! args[2]!).getD generic else generic
  | some ``GE.ge => if args.size == 4 then (cmpDist? ``LE.le args[0]! args[3]! args[2]!).getD generic else generic
  | some ``Nat.le =>
      if args.size == 2 then mkApp2 (mkConst ``distLeInt) (ofNatInt args[0]!) (ofNatInt args[1]!) else generic
  | some ``Nat.lt =>
      if args.size == 2 then mkApp2 (mkConst ``distLtInt) (ofNatInt args[0]!) (ofNatInt args[1]!) else generic
  | some ``Int.le => if args.size == 2 then mkApp2 (mkConst ``distLeInt) args[0]! args[1]! else generic
  | some ``Int.lt => if args.size == 2 then mkApp2 (mkConst ``distLtInt) args[0]! args[1]! else generic
  | some ``Int.NonNeg =>
      if args.size == 1 then
        (instDist? inst).getD (mkApp2 (mkConst ``distLeInt) (toExpr (0 : Int)) args[0]!)
      else generic
  | some ``Not =>
      -- `instDecidableNot` carries the inner instance as its last argument
      match inst.getAppFn.constName?, inst.getAppArgs.back? with
      | some ``instDecidableNot, some i => mkApp (mkConst ``distNot) (propDist args[0]! i)
      | _, _ => generic
  | some ``And | some ``Or =>
      match inst.getAppFn.constName?, inst.getAppArgs with
      | some ``instDecidableAnd, #[_, _, i, j] => mkApp2 (mkConst ``distAnd) (propDist args[0]! i) (.lam `_ (mkConst ``Unit) ((propDist args[1]! j).liftLooseBVars 0 1) .default)
      | some ``instDecidableOr, #[_, _, i, j] => mkApp2 (mkConst ``distOr) (propDist args[0]! i) (.lam `_ (mkConst ``Unit) ((propDist args[1]! j).liftLooseBVars 0 1) .default)
      | _, _ => generic
  | _ => generic

/-- Distances of the Bool `b` to `true` and to `false`. -/
partial def boolDist (b : Expr) : Expr :=
  let generic := mkApp (mkConst ``distBool) b
  let args := b.getAppArgs
  match b.getAppFn.constName? with
  | some ``BEq.beq => if args.size == 4 then
        (modDist? args[2]! args[3]!).getD ((cmpDist? ``Eq args[0]! args[2]! args[3]!).getD generic)
      else generic
  | some ``bne => if args.size == 4 then
        ((modDist? args[2]! args[3]! <|> cmpDist? ``Eq args[0]! args[2]! args[3]!).map
          (mkApp (mkConst ``distNot))).getD generic
      else generic
  | some ``and => if args.size == 2 then mkApp2 (mkConst ``distAnd) (boolDist args[0]!) (.lam `_ (mkConst ``Unit) ((boolDist args[1]!).liftLooseBVars 0 1) .default)
      else generic
  | some ``or => if args.size == 2 then mkApp2 (mkConst ``distOr) (boolDist args[0]!) (.lam `_ (mkConst ``Unit) ((boolDist args[1]!).liftLooseBVars 0 1) .default)
      else generic
  | some ``not => if args.size == 1 then mkApp (mkConst ``distNot) (boolDist args[0]!) else generic
  | some ``decide => if args.size == 2 then propDist args[0]! args[1]! else generic
  | some ``Nat.ble =>
      if args.size == 2 then mkApp2 (mkConst ``distLeInt) (ofNatInt args[0]!) (ofNatInt args[1]!) else generic
  | some ``Nat.blt =>
      if args.size == 2 then mkApp2 (mkConst ``distLtInt) (ofNatInt args[0]!) (ofNatInt args[1]!) else generic
  | some ``Int.ble' => if args.size == 2 then mkApp2 (mkConst ``distLeInt) args[0]! args[1]! else generic
  | some ``Int.blt' => if args.size == 2 then mkApp2 (mkConst ``distLtInt) args[0]! args[1]! else generic
  | some ``PastaLean.pySetEq =>
      if args.size == 5 then mkAppN (mkConst ``distSetEq) args else generic
  | some ``PastaLean.pyContains =>
      match args.toList with
      | [α, _, _, c, x] => (containsDist? α c x).getD generic
      | _ => generic
  | _ => generic

end

/-- `fun _ : Unit => d`, with `d`'s loose bound variables shifted under the new binder. -/
def distThunk (d : Expr) : Expr := .lam `_ (mkConst ``Unit) (d.liftLooseBVars 0 1) .default

def freshBranch : InstrM Nat := modifyGet fun s => (s.nextId, { s with nextId := s.nextId + 1 })

/-- An operand the distance thunk can reuse without re-evaluating: a variable or literal. -/
def cheap (e : Expr) : Bool := e.isFVar || e.isBVar || e.isLit || e.isConst || e.isSort || e.isMVar

def uniqueExprs (es : Array Expr) : Array Expr :=
  es.foldl (fun acc e => if acc.any (· == e) then acc else acc.push e) #[]

/-- Replace each non-cheap `ops[i]` in `e` with `vs[i]`. -/
def substOps (ops vs : Array Expr) (e : Expr) : Expr :=
  e.replace fun t =>
    (ops.zip vs).findSome? fun (o, v) => if !cheap o && t == o then some v else none

/-- Bind non-cheap `es` as `let`s so a distance thunk shares the decision's operands. -/
partial def withLets (es : Array Expr) (k : Array Expr → InstrM Expr) : InstrM Expr := do
  let rec go (i : Nat) (acc : Array Expr) : InstrM Expr := do
    if h : i < es.size then
      let e := es[i]
      -- inside a lambda, `instrExpr` does not open binders, so operands still have loose bvars;
      -- a `let` built in the outer MetaM context would not typecheck and drops all instrumentation
      if cheap e || e.hasLooseBVars then go (i + 1) (acc.push e)
      else
        let ty? ← try some <$> inferType e catch _ => pure none
        match ty? with
        | none => go (i + 1) (acc.push e)
        | some ty =>
            try
              let n ← mkFreshUserName `d
              withLetDecl n ty e fun x => do
                let body ← go (i + 1) (acc.push x)
                mkLetFVars (usedLetOnly := false) #[x] body
            catch _ => go (i + 1) (acc.push e)
    else k acc
  go 0 #[]

/-- Operands of a comparison Prop (and of `%` inside it), for caching. -/
def cmpOperands? (p : Expr) : Option (Expr × Expr) :=
  let args := p.getAppArgs
  match p.getAppFn.constName? with
  | some ``LE.le | some ``LT.lt | some ``GE.ge | some ``GT.gt =>
      if args.size == 4 then some (args[2]!, args[3]!) else none
  | some ``Eq | some ``Ne => if args.size == 3 then some (args[1]!, args[2]!) else none
  | some ``Nat.le | some ``Nat.lt | some ``Int.le | some ``Int.lt
  | some ``Nat.ble | some ``Nat.blt | some ``Int.ble' | some ``Int.blt' =>
      if args.size == 2 then some (args[0]!, args[1]!) else none
  | some ``Int.NonNeg => if args.size == 1 then some (toExpr (0 : Int), args[0]!) else none
  | _ => none

def pairOperands (a b : Expr) : Array Expr :=
  match modOperands? a, modOperands? b with
  | some (x, m), _ => uniqueExprs #[x, m, b]
  | none, some (x, m) => uniqueExprs #[a, x, m]
  | none, none => uniqueExprs #[a, b]

def decisionOperands (p inst : Expr) : Array Expr :=
  match cmpOperands? p with
  | some (a, b) => pairOperands a b
  | none =>
      let args := inst.getAppArgs
      if args.size == 2 && (inst.isAppOf ``Int.decLe || inst.isAppOf ``Int.decLt
          || inst.isAppOf ``Nat.decLe || inst.isAppOf ``Nat.decLt) then uniqueExprs args
      else if inst.isAppOf ``Int.decNonneg && args.size == 1 then args
      else #[]

def probeDecOn (p inst : Expr) : InstrM Expr := do
  return mkApp4 (mkConst ``covDec) p (mkNatLit (← freshBranch)) (distThunk (propDist p inst)) inst

def covBoolOn (d b : Expr) : InstrM Expr := do
  return mkApp3 (mkConst ``covBool) (mkNatLit (← freshBranch)) (distThunk d) b

/-- Whether `c`'s value can be copied and compiled on its own. -/
def copyable (c : Name) (value : Expr) : MetaM Bool := do
  let env ← getEnv
  if !isProgramConst c then return false
  if (Compiler.getImplementedBy? env c).isSome || isExtern env c || (← isMatcher c) then return false
  return !value.getUsedConstants.any fun d =>
    isRecCore env d || d == ``WellFounded.fix || d.isStr && (d.getString! == "brecOn" || d.getString! == "binductionOn")

mutual

partial def instrExpr (e : Expr) : InstrM Expr := do
  match e with
  | .app .. =>
      let fn := e.getAppFn
      let args ← e.getAppArgs.mapM instrExpr
      let fn' ← match fn with
        | .const c us => pure (Expr.const (← instrConst c) us)
        | f => instrExpr f
      match fn.constName?, args.size with
      | some ``ite, 5 | some ``dite, 5 =>
          let p := args[1]!; let inst := args[2]!
          let ops := decisionOperands p inst
          withLets ops fun vs => do
            let args := args.map (substOps ops vs)
            return mkAppN fn' (args.set! 2 (← probeDecOn args[1]! args[2]!))
      | some ``decide, 2 =>
          let ops := decisionOperands args[0]! args[1]!
          withLets ops fun vs => do
            let p := substOps ops vs args[0]!
            let inst := substOps ops vs args[1]!
            return mkApp2 fn' p (← probeDecOn p inst)
      | some ``BEq.beq, 4 =>
          let ops := pairOperands args[2]! args[3]!
          withLets ops fun vs => do
            let args := args.map (substOps ops vs)
            let b := mkAppN fn' args
            if (modDist? args[2]! args[3]!).isSome || (scalarKind? args[0]!).isSome then
              return ← covBoolOn (boolDist b) b
            if args[0]!.isAppOfArity ``List 1 then
              -- the list's element `BEq` is the argument of the list's own `BEq` (`List.instBEq`)
              let some elemInst := (if args[1]!.isAppOfArity ``List.instBEq 2 then some args[1]!.appArg! else none)
                | return b
              let d := mkAppN (mkConst ``distEqList) #[args[0]!.appArg!, elemInst, args[2]!, args[3]!]
              return ← covBoolOn d b
            return b
      | some ``bne, 4 =>
          let ops := pairOperands args[2]! args[3]!
          withLets ops fun vs => do
            let args := args.map (substOps ops vs)
            let b := mkAppN fn' args
            if (modDist? args[2]! args[3]!).isSome || (scalarKind? args[0]!).isSome then
              return ← covBoolOn (boolDist b) b
            return b
      | some ``Nat.ble, 2 | some ``Nat.blt, 2 | some ``Int.ble', 2 | some ``Int.blt', 2 =>
          let ops := uniqueExprs args
          withLets ops fun vs => do
            let args := args.map (substOps ops vs)
            let b := mkAppN fn' args
            return ← covBoolOn (boolDist b) b
      | some ``PastaLean.pySetEq, 5 | some ``PastaLean.pyContains, 5 =>
          let ops := uniqueExprs #[args[3]!, args[4]!]
          withLets ops fun vs => do
            let args := args.map (substOps ops vs)
            let b := mkAppN fn' args
            return ← covBoolOn (boolDist b) b
      | _, _ => return mkAppN fn' args
  | .const c us => return .const (← instrConst c) us
  | .lam n t b bi =>
      -- open the binder so operand `let`s see fvars (otherwise they sit under loose bvars and a
      -- `let` built in the outer context fails to typecheck, which drops all instrumentation)
      withLocalDecl n bi t fun x => do
        mkLambdaFVars #[x] (← instrExpr (b.instantiate1 x))
  | .letE n t v b nd =>
      let v' ← instrExpr v
      withLetDecl n t v' fun x => do
        mkLetFVars (usedLetOnly := false) #[x] (← instrExpr (b.instantiate1 x))
  | .mdata d b => return .mdata d (← instrExpr b)
  | .proj s i b => return .proj s i (← instrExpr b)
  | _ => return e

/-- The name of `c`'s instrumented copy (queued for `instrument` to build), or `c` itself when it
cannot be copied. A `partial def` is an opaque constant whose code is `c._unsafe_rec`, which names
itself for its recursive calls: both names map to the one copy, built from that code. -/
partial def instrConst (c : Name) : InstrM Name := do
  let c := match c with | .str p "_unsafe_rec" => p | c => c
  let s ← get
  if let some c' := s.done[c]? then return c'
  if s.budget == 0 then return c
  let some d := defBody? (← getEnv) c | return c
  if !(← copyable c d.value) then
    modify fun s => { s with done := s.done.insert c c }
    return c
  let c' := c.str s!"_cov{← instrRound.get}"
  modify fun s => { s with done := s.done.insert c c', queue := s.queue.push (c, c', d), budget := s.budget - 1 }
  return c'

end

/-- `es` with every reachable program/library definition replaced by its instrumented copy, and the
number of probes placed. The copies are `unsafe` and added as one mutual block (library code is
mutually recursive); if the block does not build, `es` come back uninstrumented. -/
def instrument (es : Array Expr) : MetaM (Array Expr × Nat) := do
  instrRound.modify (· + 1)
  let (out, st) ← (do
      let es' ← es.mapM instrExpr
      let mut decls : Array DefinitionVal := #[]
      let mut i := 0
      while i < (← get).queue.size do
        let (_, c', d) := (← get).queue[i]!
        decls := decls.push { d with name := c', value := ← instrExpr d.value, hints := .opaque, safety := .unsafe }
        i := i + 1
      return (es', decls)).run {}
  let (es', decls) := out
  if decls.isEmpty then return (es', st.nextId)
  let saved ← saveState
  try
    addDecl (.mutualDefnDecl decls.toList)
    compileDecls (decls.map (·.name))
    return (es', st.nextId)
  catch _ =>
    saved.restore
    return (es, 0)

end PastaLean.Refute
