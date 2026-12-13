import PastaLean.PyGens.Core.JsonBasic

open Lean Std

namespace PastaLean

/-!
Rewrite calls to functions with `*args` / `**kwargs` so those parameters are ordinary list / dict
arguments. `def f(*nums, **opts); f(1, 2, a=3)` becomes `f([1, 2], {"a": 3})` in the IR, matching
the Lean binders `functionArgInfos` emits. Runs as part of `desugarAst`, before type inference.
-/

/-- Python parameter groups that `*args`/`**kwargs` belong to. -/
structure VariadicSig where
  posNames : Array String
  posDefaults : Array (Option Json)
  kwonlyNames : Array String
  kwonlyDefaults : Array (Option Json)
  hasVararg : Bool
  hasKwarg : Bool
  deriving Inhabited

private def jsonList (elts : Array Json) : Json :=
  Json.mkObj [("node_type", Json.str "List"), ("elts", Json.arr elts)]

private def jsonDict (entries : Array Json) : Json :=
  Json.mkObj [("node_type", Json.str "Dict"), ("entries", Json.arr entries)]

private def jsonBinAdd (l r : Json) : Json :=
  Json.mkObj [("node_type", Json.str "BinOp"), ("op", Json.str "add"), ("left", l), ("right", r)]

private def jsonConstStr (s : String) : Json :=
  Json.mkObj [("node_type", Json.str "Constant"), ("value", Json.str s)]

private def jsonDictEntry (key val : Json) : Json :=
  Json.mkObj [("key", key), ("value", val)]

private def jsonDictSpread (d : Json) : Json :=
  Json.mkObj [("spread", d)]

private def isStarred (j : Json) : Bool := jsonNodeType? j == some "Starred"

private def starredValue? (j : Json) : Option Json :=
  if isStarred j then (j.getObjVal? "value").toOption else none

private def argName? (arg : Json) : Option String :=
  (arg.getObjValAs? String "arg").toOption

private def argsGroup (args : Json) (field : String) : Array Json :=
  (args.getObjValAs? (Array Json) field).toOption.getD #[]

private def argsStar? (args : Json) (field : String) : Option Json :=
  match (args.getObjVal? field).toOption with
  | some v => if v.isNull then none else some v
  | none => none

/-- Signature of a `FunctionDef` / `Lambda` that has `*args` and/or `**kwargs`. -/
def variadicSig? (fn : Json) : Option VariadicSig := do
  let a ← (fn.getObjVal? "args").toOption
  let hasVararg := (argsStar? a "vararg").isSome
  let hasKwarg := (argsStar? a "kwarg").isSome
  guard (hasVararg || hasKwarg)
  let pos := argsGroup a "posonlyargs" ++ argsGroup a "args"
  let posNames := pos.filterMap argName?
  let defaults := (a.getObjValAs? (Array Json) "defaults").toOption.getD #[]
  let offset := pos.size - defaults.size
  let posDefaults := (Array.range pos.size).map fun i =>
    if i ≥ offset then defaults[i - offset]? else none
  let kwonly := argsGroup a "kwonlyargs"
  let kwonlyNames := kwonly.filterMap argName?
  let kwDefs := (a.getObjValAs? (Array Json) "kw_defaults").toOption.getD #[]
  let kwonlyDefaults := (Array.range kwonly.size).map fun i =>
    match kwDefs[i]? with
    | some v => if v.isNull then none else some v
    | none => none
  some { posNames, posDefaults, kwonlyNames, kwonlyDefaults, hasVararg, hasKwarg }

private def mergeSigs (a b : Std.HashMap String VariadicSig) : Std.HashMap String VariadicSig :=
  b.fold (fun m k v => m.insert k v) a

private partial def collectVariadicSigs : Json → Std.HashMap String VariadicSig
  | json =>
    let here : Std.HashMap String VariadicSig :=
      match jsonNodeType? json, (json.getObjValAs? String "name").toOption, variadicSig? json with
      | some "FunctionDef", some nm, some sig => (∅ : Std.HashMap String VariadicSig).insert nm sig
      | some "ClassDef", some cls, _ =>
          let methods := (json.getObjValAs? (Array Json) "methods").toOption.getD #[]
            ++ (json.getObjValAs? (Array Json) "body").toOption.getD #[]
          methods.foldl (fun m mjson =>
            match (mjson.getObjValAs? String "name").toOption, variadicSig? mjson with
            | some mn, some sig => m.insert mn sig |>.insert s!"{cls}.{mn}" sig
            | _, _ => m) {}
      | _, _, _ => {}
    match json with
    | .arr xs => xs.foldl (fun acc x => mergeSigs acc (collectVariadicSigs x)) here
    | .obj fs => fs.toList.foldl (fun acc (_, v) => mergeSigs acc (collectVariadicSigs v)) here
    | _ => here

private inductive RestChunk where
  | elt (j : Json)
  | spread (j : Json)
  deriving Inhabited

private def combineRest (chunks : Array RestChunk) : Json :=
  if chunks.isEmpty then jsonList #[]
  else if chunks.all (fun | .elt _ => true | .spread _ => false) then
    jsonList (chunks.filterMap fun | .elt j => some j | .spread _ => none)
  else if chunks.size == 1 then
    match chunks[0]! with
    | .spread j => j
    | .elt j => jsonList #[j]
  else
    let asList : RestChunk → Json
      | .elt j => jsonList #[j]
      | .spread j => j
    chunks.toList.drop 1 |>.foldl (fun acc c => jsonBinAdd acc (asList c)) (asList chunks[0]!)

private def combineKw (pairs : Array (String × Json)) (unpacks : Array Json) : Json :=
  let entries :=
    (pairs.map fun (k, v) => jsonDictEntry (jsonConstStr k) v)
      ++ unpacks.map jsonDictSpread
  jsonDict entries

/-- Pack one call against `sig`. `none` when the call cannot be rewritten soundly (a `*xs` that
would have to fill positional parameters, or a missing required argument). -/
def packVariadicCall? (sig : VariadicSig) (args : Array Json)
    (keywords : List (String × Json)) (kwUnpacks : Array Json) : Option (Array Json) := do
  let nPos := sig.posNames.size
  -- A `*xs` that would have to fill positional parameters needs runtime unpacking; leave the call.
  if args.any isStarred then
    let nLeading := (args.findIdx? isStarred).getD args.size
    if nLeading < nPos then none
  let mut posSlots : Array (Option Json) := Array.replicate nPos none
  let mut rest : Array RestChunk := #[]
  let mut i : Nat := 0
  for arg in args do
    match starredValue? arg with
    | some v => rest := rest.push (.spread v)
    | none =>
        if i < nPos then
          posSlots := posSlots.set! i (some arg)
          i := i + 1
        else
          rest := rest.push (.elt arg)
  let mut kwonlySlots : Array (Option Json) := Array.replicate sig.kwonlyNames.size none
  let mut extraKw : Array (String × Json) := #[]
  for (k, v) in keywords do
    if let some j := sig.posNames.findIdx? (· == k) then
      if (posSlots[j]?).join.isNone then
        posSlots := posSlots.set! j (some v)
      else extraKw := extraKw.push (k, v)
    else if let some j := sig.kwonlyNames.findIdx? (· == k) then
      kwonlySlots := kwonlySlots.set! j (some v)
    else
      extraKw := extraKw.push (k, v)
  -- Fill remaining positional / keyword-only slots from defaults.
  for j in [0:nPos] do
    if (posSlots[j]?).join.isNone then
      let some d := sig.posDefaults[j]? |>.join | none
      posSlots := posSlots.set! j (some d)
  for j in [0:sig.kwonlyNames.size] do
    if (kwonlySlots[j]?).join.isNone then
      let some d := sig.kwonlyDefaults[j]? |>.join | none
      kwonlySlots := kwonlySlots.set! j (some d)
  let posArgs := posSlots.filterMap id
  guard (posArgs.size == nPos)
  let kwonlyArgs := kwonlySlots.filterMap id
  guard (kwonlyArgs.size == sig.kwonlyNames.size)
  -- Leftover named args with no `**kwargs` cannot be absorbed.
  if !sig.hasKwarg && (!extraKw.isEmpty || !kwUnpacks.isEmpty) then none
  let mut out := posArgs
  if sig.hasVararg then out := out.push (combineRest rest)
  out := out ++ kwonlyArgs
  if sig.hasKwarg then out := out.push (combineKw extraKw kwUnpacks)
  some out

private def keywordsOf (call : Json) : List (String × Json) :=
  match (call.getObjVal? "keywords").toOption with
  | some kws =>
      match kws.getObj? with
      | .ok m => m.toList
      | .error _ => []
  | none => []

private def kwUnpacksOf (call : Json) : Array Json :=
  (call.getObjValAs? (Array Json) "kw_unpacks").toOption.getD #[]

private def packOneCall (sigs : Std.HashMap String VariadicSig) (call : Json) : Json :=
  if jsonNodeType? call != some "Call" then call
  else if (call.getObjValAs? Bool "_variadic_packed").toOption == some true then call
  else
    let func := (call.getObjVal? "func").toOption
    let name? := func.bind fun f =>
      if jsonNodeType? f == some "Name" then (f.getObjValAs? String "id").toOption else none
    match name?, name?.bind (sigs.get? ·) with
    | some _, some sig =>
        let args := (call.getObjValAs? (Array Json) "args").toOption.getD #[]
        match packVariadicCall? sig args (keywordsOf call) (kwUnpacksOf call) with
        | some newArgs =>
            call.setObjVal! "args" (Json.arr newArgs)
              |>.setObjVal! "keywords" (Json.mkObj [])
              |>.setObjVal! "kw_unpacks" (Json.arr #[])
              |>.setObjVal! "_variadic_packed" (Json.bool true)
        | none => call
    | _, _ => call

private partial def rewriteCalls (sigs : Std.HashMap String VariadicSig) : Json → Json
  | .arr xs => Json.arr (xs.map (rewriteCalls sigs))
  | .obj fs =>
      let j := Json.mkObj (fs.toList.map fun (k, v) => (k, rewriteCalls sigs v))
      packOneCall sigs j
  | j => j

/-- Rewrite every call to a `*args`/`**kwargs` function so those parameters are a list and a dict. -/
def packVariadicCalls (json : Json) : Json :=
  let sigs := collectVariadicSigs json
  if sigs.isEmpty then json else rewriteCalls sigs json

end PastaLean
