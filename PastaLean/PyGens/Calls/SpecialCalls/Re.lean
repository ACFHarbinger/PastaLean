import PastaLean.PyGens.Calls.CallEffects
import PastaLean.PyGens.Calls.CallShared

open Lean Meta Elab Term Qq Std

namespace PastaLean

/-- The `re` member of an imported `re.*` call. -/
def reMember? (json : Json) : Option String :=
  match json.getObjValAs? String "library_module", json.getObjValAs? String "library_member" with
  | .ok "re", .ok m => some m
  | _, _ => none

/-- Stamp a `sub`/`subn` callable `repl` so `m.group(…)` elaborates on `Libraries.re.Match`. -/
def stampReplLambda (replJson : Json) (fallback : TSyntax `term) : PygenM (TSyntax `term) := do
  typedUnaryLambdaCode replJson fallback (some (← `(Libraries.re.Match)))

/-- `re.sub`/`re.subn` (module) or `pattern.sub`/`pattern.subn` (method) with a lambda `repl`. -/
def lowerReCallTerm? (funcJson : Json) (argsArray : Array Json) (argsCodes : Array (TSyntax `term))
    (keyWordsMap : PyKeywordArgs) : PygenM (Option (TSyntax `term)) := do
  let named ← keyWordsMap.toList.toArray.mapM fun (n, v) => do return (n.toName, ← getCode v `term)
  if let some member := reMember? funcJson then
    unless member == "sub" || member == "subn" do return none
    unless argsArray.size ≥ 2 do return none
    unless jsonNodeType? argsArray[1]! == some "Lambda" do return none
    let some leanName ← jsonLibraryMappedName? funcJson | return none
    let repl ← stampReplLambda argsArray[1]! argsCodes[1]!
    some <$> mkAppNamed (mkIdent leanName) (argsCodes.set! 1 repl) named
  else if jsonNodeType? funcJson == some "Attribute" then
    let attr := (funcJson.getObjValAs? String "attr").toOption.getD ""
    unless attr == "sub" || attr == "subn" do return none
    unless argsArray.size ≥ 1 do return none
    unless jsonNodeType? argsArray[0]! == some "Lambda" do return none
    let .ok recvJson := funcJson.getObjValAs? Json "value" | return none
    let recv ← getCode recvJson `term
    let repl ← stampReplLambda argsArray[0]! argsCodes[0]!
    let args := #[repl] ++ argsCodes.extract 1 argsCodes.size
    some <$> mkAppNamed (← `($recv.$(mkIdent attr.toName):ident)) args named
  else return none

end PastaLean
