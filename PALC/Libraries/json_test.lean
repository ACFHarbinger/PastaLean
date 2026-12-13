import Libraries.json.Decoder
import Libraries.json.Encoder

/-! `json` runtime: insertion-ordered objects, `object_hook` / `object_pairs_hook`, `default`. -/

namespace PALC.Libraries.json_test
open Libraries.json PastaLean ProofMode

def runProof {α} (x : PyProofM α) : Option α :=
  match x.run default with
  | (.ok v, _) => some v
  | _ => none

#guard (pyAnyDictPairs (PyAny.dict [(.str "z", .int 1), (.str "a", .int 2)])) ==
        [("z", PyAny.int 1), ("a", PyAny.int 2)]

def starHook (d : PyAny) : PyAny :=
  match d with
  | .dict kvs =>
      .dict (kvs.map fun (k, v) =>
        match k with | .str s => (.str ("*" ++ s), v) | _ => (k, v))
  | o => o

#guard DecodeHooks.apply { objectHook := starHook }
        (PyAny.dict [(.str "a", .int 1)]) ==
        PyAny.dict [(.str "*a", .int 1)]

def keysHook (ps : List (String × PyAny)) : PyAny :=
  .list (ps.map fun (k, _) => .str k)

#guard DecodeHooks.apply { objectPairsHook := some keysHook }
        (PyAny.dict [(.str "z", .int 1), (.str "a", .int 2)]) ==
        PyAny.list [.str "z", .str "a"]

#guard (match runProof (loads "{\"a\": 1}" (object_hook := starHook)) with
        | some (.dict kvs) => kvs.map (fun (k, _) => k) == [.str "*a"]
        | _ => false)

#guard (match runProof (loads "{\"z\": 1, \"a\": 2}" (object_pairs_hook := some keysHook)) with
        | some (.list xs) => xs == [.str "z", .str "a"]
        | _ => false)

#guard (runProof (dumps (PyAny.dict [(.str "z", .int 1), (.str "a", .int 2), (.str "m", .int 3)]))) ==
        some "{\"z\": 1, \"a\": 2, \"m\": 3}"

#guard (runProof (dumps (.int 1) (default := some (fun _ => .str "nope")))) == some "1"

end PALC.Libraries.json_test
