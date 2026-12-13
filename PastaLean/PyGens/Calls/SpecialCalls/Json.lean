import PastaLean.PyGens.Calls.CallEffects
import PastaLean.PyGens.Calls.CallShared

open Lean Meta Elab Term Qq Std

namespace PastaLean

/-- The `json` member of an imported `json.*` call. -/
def jsonMember? (json : Json) : Option String :=
  match json.getObjValAs? String "library_module", json.getObjValAs? String "library_member" with
  | .ok "json", .ok m => some m
  | _, _ => none

/-- A dict literal as an insertion-ordered `PyAny.dict` (not a `Std.HashMap`). -/
def dictLiteralAsPyAny? (json : Json) : PygenM (Option (TSyntax `term)) := do
  unless jsonNodeType? json == some "Dict" do return none
  let entries := (json.getObjValAs? (Array Json) "entries").toOption.getD #[]
  if entries.any (fun e => (e.getObjVal? "spread").toOption.isSome) then return none
  let kvs ← entries.mapM fun e => do
    let .ok k := e.getObjValAs? Json "key" | throwError "Dict entry is missing a 'key' field"
    let .ok v := e.getObjValAs? Json "value" | throwError "Dict entry is missing a 'value' field"
    `((($(← getCode k `term) : PastaLean.PyAny), ($(← getCode v `term) : PastaLean.PyAny)))
  return some (← `(PastaLean.PyAny.dict [$kvs,*]))

/-- Stamp `object_hook`/`default` as `PyAny → PyAny` and `object_pairs_hook` as
`List (String × PyAny) → PyAny`; wrap the Option parameters in `some`. -/
def jsonHookTerm (n : String) (v : Json) : PygenM (TSyntax `term) := do
  let c ← getCode v `term
  match n with
  | "object_pairs_hook" =>
      let ty ← `(List (String × PastaLean.PyAny))
      let stamped ← typedUnaryLambdaCode v c (some ty)
      `(some (fun (ps : List (String × PastaLean.PyAny)) ↦ ($stamped ps : PastaLean.PyAny)))
  | "object_hook" | "default" =>
      let stamped ← typedUnaryLambdaCode v c (some (← `(PastaLean.PyAny)))
      let applied ← `(fun (x : PastaLean.PyAny) ↦ ($stamped x : PastaLean.PyAny))
      if n == "default" then `(some $applied) else pure applied
  | _ => pure c

def jsonNamedArgs (kw : PyKeywordArgs) : PygenM (Array (Name × TSyntax `term)) := do
  kw.toList.toArray.mapM fun (n, v) => do
    let c ← if n == "object_hook" || n == "object_pairs_hook" || n == "default" then
      jsonHookTerm n v
    else getCode v `term
    return (n.toName, c)

def jsonCallJson (member : String) (args : Array Json) (kw : PyKeywordArgs) : Json :=
  let func := Json.mkObj
    [("node_type", Json.str "Attribute"), ("attr", Json.str member),
      ("library_module", Json.str "json"), ("library_member", Json.str member),
      ("value", Json.mkObj [("node_type", Json.str "Name"), ("id", Json.str "json")])]
  Json.mkObj
    [("node_type", Json.str "Call"), ("func", func), ("args", Json.arr args),
      ("keywords", Json.mkObj kw.toList), ("effect_mode", Json.str "except")]

def attrCallJson (recv : Json) (attr : String) (args : Array Json) : Json :=
  Json.mkObj
    [("node_type", Json.str "Call"),
      ("func", Json.mkObj [("node_type", Json.str "Attribute"), ("value", recv),
        ("attr", Json.str attr)]),
      ("args", Json.arr args), ("keywords", Json.mkObj [])]

def dumpsFuncJson : Json :=
  Json.mkObj
    [("node_type", Json.str "Attribute"), ("attr", Json.str "dumps"),
      ("library_module", Json.str "json"), ("library_member", Json.str "dumps"),
      ("value", Json.mkObj [("node_type", Json.str "Name"), ("id", Json.str "json")])]

/-- `json.dumps(obj, **kw)`, boxing a dict literal as insertion-ordered `PyAny.dict`. -/
def dumpsTerm (obj : Json) (kw : PyKeywordArgs) : PygenM (Option (TSyntax `term)) := do
  let some leanName ← jsonLibraryMappedName? dumpsFuncJson | return none
  let boxed ← dictLiteralAsPyAny? obj
  let arg ← match boxed with | some t => pure t | none => getCode obj `term
  let named ← jsonNamedArgs kw
  some <$> mkAppNamed (mkIdent leanName) #[arg] named

/-- `json.load(fp, **kw)` → `json.loads(fp.read(), **kw)`; `json.dump(obj, fp, **kw)` →
`fp.write(json.dumps(obj, **kw))`. Dict literals to `dumps` box as insertion-ordered `PyAny.dict`. -/
def lowerJsonCallTerm? (funcJson : Json) (argsArray : Array Json) (argsCodes : Array (TSyntax `term))
    (keyWordsMap : PyKeywordArgs) : PygenM (Option (TSyntax `term)) := do
  let some member := jsonMember? funcJson | return none
  match member with
  | "load" =>
      unless argsArray.size == 1 do return none
      let readCall := attrCallJson argsArray[0]! "read" #[]
      getCode (jsonCallJson "loads" #[readCall] keyWordsMap) `term
  | "loads" | "dumps" =>
      unless argsArray.size ≥ 1 do return none
      let some leanName ← jsonLibraryMappedName? funcJson | return none
      let obj ← match member, ← dictLiteralAsPyAny? argsArray[0]! with
        | "dumps", some t => pure t
        | _, _ => pure argsCodes[0]!
      let named ← jsonNamedArgs keyWordsMap
      let rest := argsCodes.extract 1 argsCodes.size
      some <$> mkAppNamed (mkIdent leanName) (#[obj] ++ rest) named
  | "dump" =>
      unless argsArray.size == 2 do return none
      let some dumpsT ← dumpsTerm argsArray[0]! keyWordsMap | return none
      let recv ← getCode argsArray[1]! `term
      some <$> `(($recv).write $dumpsT)
  | _ => return none

def lowerJsonCallDoElem? (funcJson : Json) (argsArray : Array Json) (_argsCodes : Array (TSyntax `term))
    (keyWordsMap : PyKeywordArgs) : PygenM (Option (TSyntax `doElem)) := do
  let some member := jsonMember? funcJson | return none
  match member with
  | "dump" =>
      unless argsArray.size == 2 do return none
      let some dumpsT ← dumpsTerm argsArray[0]! keyWordsMap | return none
      let recvJson := argsArray[1]!
      match jsonNodeType? recvJson, (recvJson.getObjValAs? String "id").toOption with
      | some "Name", some id =>
          let recv := mkIdent id.toName
          some <$> `(doElem| $recv:ident := ($recv).write (← $dumpsT:term))
      | _, _ =>
          let recv ← getCode recvJson `term
          some <$> `(doElem| let _ := ($recv).write (← $dumpsT:term))
  | "load" =>
      unless argsArray.size == 1 do return none
      let t ← lowerJsonCallTerm? funcJson argsArray _argsCodes keyWordsMap
      match t with
      | some t => some <$> `(doElem| let _ := $t)
      | none => return none
  | _ => return none

end PastaLean
