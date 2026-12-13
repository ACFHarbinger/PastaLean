import PastaLean.Imports
import PastaLean.PyAPI.PyPanic

/-!
# `eval()` — a runtime arithmetic-expression evaluator

Python's `eval` on a runtime-built *string* (e.g. `do_algebra` assembles `"2+3*4-5"`) cannot use Lean's
elaboration-time `evalExpr` (the `py_term%` macro path) — that needs the compiler environment, which a
compiled/`lean --run` twin does not carry. Instead this is a total, pure recursive-descent evaluator
over the integer-arithmetic sublanguage Python `eval` is actually used for in this corpus:

  `**` (right-assoc, highest) > unary `+`/`-` > `* // / %` (left) > `+ -` (left), with parentheses.

Malformed input is a `SyntaxError`; `/` `//` `%` by zero is a `ZeroDivisionError`.
-/

namespace PastaLean

private abbrev Toks := List Char

private def skipWs (cs : Toks) : Toks := cs.dropWhile (· == ' ')

private def readInt (cs : Toks) : Option (Int × Toks) :=
  let ds := cs.takeWhile Char.isDigit
  let rest := cs.dropWhile Char.isDigit
  if ds.isEmpty then none
  else
    match (String.ofList ds).toInt? with
    | some n => some (n, rest)
    | none => none

private def pyEvalDiv (op : Char) (acc v : Int) : Int :=
  if v == 0 then pyPanic "ZeroDivisionError: integer division or modulo by zero"
  else match op with
    | '%' => Int.fmod acc v
    | _ => Int.fdiv acc v

mutual
  /-- `expr := term (('+' | '-') term)*` -/
  private partial def pExpr (cs : Toks) : Option (Int × Toks) := do
    let (v, r) ← pTerm cs
    pAdd v r
  private partial def pAdd (acc : Int) (cs : Toks) : Option (Int × Toks) :=
    match skipWs cs with
    | '+' :: r => do let (v, r') ← pTerm r; pAdd (acc + v) r'
    | '-' :: r => do let (v, r') ← pTerm r; pAdd (acc - v) r'
    | r => some (acc, r)
  /-- `term := pow (('*' | '//' | '/' | '%') pow)*` -/
  private partial def pTerm (cs : Toks) : Option (Int × Toks) := do
    let (v, r) ← pPow cs
    pMul v r
  private partial def pMul (acc : Int) (cs : Toks) : Option (Int × Toks) :=
    match skipWs cs with
    | '/' :: '/' :: r => do let (v, r') ← pPow r; pMul (pyEvalDiv '/' acc v) r'
    | '*' :: r        => do let (v, r') ← pPow r; pMul (acc * v) r'
    | '/' :: r        => do let (v, r') ← pPow r; pMul (pyEvalDiv '/' acc v) r'
    | '%' :: r        => do let (v, r') ← pPow r; pMul (pyEvalDiv '%' acc v) r'
    | r => some (acc, r)
  /-- `pow := atom ('**' pow)?`  — right-associative, above the multiplicatives. -/
  private partial def pPow (cs : Toks) : Option (Int × Toks) := do
    let (base, r) ← pAtom cs
    match skipWs r with
    | '*' :: '*' :: r2 => do let (e, r3) ← pPow r2; some (base ^ e.toNat, r3)
    | r2 => some (base, r2)
  /-- `atom := number | '(' expr ')' | ('+' | '-') atom` -/
  private partial def pAtom (cs : Toks) : Option (Int × Toks) :=
    match skipWs cs with
    | '(' :: r => do
        let (v, r') ← pExpr r
        match skipWs r' with
        | ')' :: r'' => some (v, r'')
        | _ => none
    | '-' :: r => do let (v, r') ← pAtom r; some (-v, r')
    | '+' :: r => pAtom r
    | cs' => readInt cs'
end

/-- `eval(s)` over the integer-arithmetic sublanguage (`+ - * / // % **`, parens). -/
def pyEval (s : String) : Int :=
  match pExpr s.toList with
  | some (v, rest) =>
    match skipWs rest with
    | [] => v
    | _ => pyPanic "SyntaxError: invalid syntax"
  | none => pyPanic "SyntaxError: invalid syntax"

end PastaLean
