import TypeInfer

/-! Unit checks for the typing rules and the fixpoint. Each `#guard` fails the build if false. -/

open Lean TypeInfer
open TypeInfer.PyType (join)

/-! ### IR builders (matching what `node_visitor.py` emits) -/

private def name (id : String) : Json := Json.mkObj [("node_type", .str "Name"), ("id", .str id)]
private def const (v : Json) (kind : String := "") : Json :=
  let base := [("node_type", Json.str "Constant"), ("value", v)]
  Json.mkObj (if kind.isEmpty then base else base ++ [("python_literal_kind", .str kind)])
private def listOf (elts : List Json) : Json :=
  Json.mkObj [("node_type", .str "List"), ("elts", Json.arr elts.toArray)]
private def binop (op : String) (l r : Json) : Json :=
  Json.mkObj [("node_type", .str "BinOp"), ("op", .str op), ("left", l), ("right", r)]
private def call (fn : Json) (args : List Json) : Json :=
  Json.mkObj [("node_type", .str "Call"), ("func", fn), ("args", Json.arr args.toArray), ("keywords", Json.arr #[])]
private def attr (recv : Json) (a : String) : Json :=
  Json.mkObj [("node_type", .str "Attribute"), ("value", recv), ("attr", .str a)]
private def subscript (c i : Json) : Json :=
  Json.mkObj [("node_type", .str "Subscript"), ("value", c), ("slice", i)]

private def envOf (kvs : List (String × PyType)) : Env :=
  kvs.foldl (fun m (k, v) => m.insert k v) (Std.HashMap.emptyWithCapacity)

/-! ### `typeOfExpr` — expression typing under an environment -/

-- Name lookup (the case whose double-read bug made every lookup fail).
#guard typeOfExpr {} (envOf [("x", .int)]) (name "x") == PyType.int
#guard typeOfExpr {} (envOf []) (name "x") == PyType.unknown

-- Arithmetic promotes; `int + int` stays int (not ℚ), `int + float` is float.
#guard typeOfExpr {} (envOf [("x", .int)]) (binop "add" (name "x") (const (.num 1))) == PyType.int
#guard typeOfExpr {} (envOf [("x", .float)]) (binop "add" (name "x") (const (.num 1))) == PyType.float
-- Python `/` is true division: `int / int` is a `float`, never an `int`.
#guard typeOfExpr {} (envOf [("x", .int)]) (binop "div" (name "x") (const (.num 2))) == PyType.float
#guard typeOfExpr {} (envOf [("x", .int)]) (binop "floordiv" (name "x") (const (.num 2))) == PyType.int
-- `[0] * n` is a list, not arithmetic.
#guard typeOfExpr {} (envOf [("n", .int)]) (binop "mul" (listOf [const (.num 0)]) (name "n")) == .list .int
#guard typeOfExpr {} (envOf [("n", .int)]) (binop "mul" (const (.num 2)) (name "n")) == PyType.int

-- Subscript reads the element / value type.
#guard typeOfExpr {} (envOf [("xs", .list .str)]) (subscript (name "xs") (const (.num 0))) == PyType.str
#guard typeOfExpr {} (envOf [("d", .dict .str .int)]) (subscript (name "d") (const (.str "k"))) == PyType.int

-- Builtins and methods.
#guard typeOfExpr {} (envOf [("xs", .list .int)]) (call (name "len") [name "xs"]) == PyType.int
#guard typeOfExpr {} (envOf []) (call (name "range") [const (.num 5)]) == .list .int
#guard typeOfExpr {} (envOf [("s", .str)]) (call (attr (name "s") "split") [const (.str ",")]) == .list .str
-- `d.get(k)` is `Optional[V]` (runtime `pyGetOpt?`); `d.get(k, default)` is `V`.
#guard typeOfExpr {} (envOf [("d", .dict .str .int)]) (call (attr (name "d") "get") [const (.str "k")]) == PyType.opt .int
#guard typeOfExpr {} (envOf [("d", .dict .str .int)]) (call (attr (name "d") "get") [const (.str "k"), const (.num 0)]) == PyType.int
#guard typeOfExpr {} (envOf [("d", .dict .str .int)]) (call (attr (name "d") "items") []) == .list (.tuple [.str, .int])
-- `zip` of float lists is `list[tuple[float, float]]` (not unknown / not a rational pair).
#guard typeOfExpr {} (envOf [("xs", .list .float), ("ys", .list .float)])
  (call (name "zip") [name "xs", name "ys"]) == .list (.tuple [.float, .float])

/-! ### `applyStmt` — how a statement updates the environment -/

private def assign (target value : Json) : Json :=
  Json.mkObj [("node_type", .str "Assign"), ("target", target), ("value", value)]
private def exprStmt (value : Json) : Json :=
  Json.mkObj [("node_type", .str "Expr"), ("value", value)]

-- `xs = []` then `xs.append(3)` teaches `xs : list[int]` even though the literal was empty.
#guard
  let e0 := applyStmt {} (envOf []) (assign (name "xs") (listOf []))
  let e1 := applyStmt {} e0 (exprStmt (call (attr (name "xs") "append") [const (.num 3)]))
  e1.get? "xs" == some (.list .int)

-- `d = {}` then `d["k"] = 5` teaches `d : dict[str, int]`.
#guard
  let e0 := applyStmt {} (envOf []) (assign (name "d")
    (Json.mkObj [("node_type", .str "Dict"), ("entries", Json.arr #[])]))
  let e1 := applyStmt {} e0 (assign (subscript (name "d") (const (.str "k"))) (const (.num 5)))
  e1.get? "d" == some (.dict .str .int)

-- `for i in range(n)` binds `i : int`.
#guard
  (applyStmt {} (envOf []) (Json.mkObj
    [("node_type", .str "For"), ("target", name "i"), ("iter", call (name "range") [name "n"])])).get? "i"
  == some PyType.int

-- Conflicting assignments join to `any`, which is left unstamped (no wrong type ascribed).
#guard
  let e0 := applyStmt {} (envOf []) (assign (name "v") (const (.num 1)))
  let e1 := applyStmt {} e0 (assign (name "v") (const (.str "s")))
  e1.get? "v" == some PyType.any

-- A call resolves through `sigs`: if `helper` returns `str`, then `x = helper()` gives `x : str`.
#guard
  let sigs : Sigs := (Std.HashMap.emptyWithCapacity).insert "helper" .str
  typeOfExpr sigs (envOf []) (call (name "helper") []) == PyType.str
-- A builtin still wins over `sigs` (a user function named `len` can't hijack the builtin).
#guard
  let sigs : Sigs := (Std.HashMap.emptyWithCapacity).insert "len" .str
  typeOfExpr sigs (envOf [("xs", .list .int)]) (call (name "len") [name "xs"]) == PyType.int

/-! ### `collectSigs` — a function's return type, to a fixpoint -/

private def funcDef (fname : String) (body : List Json) : Json :=
  Json.mkObj [("node_type", .str "FunctionDef"), ("name", .str fname),
    ("args", Json.mkObj [("args", Json.arr #[])]), ("body", Json.arr body.toArray)]
private def ret (v : Json) : Json := Json.mkObj [("node_type", .str "Return"), ("value", v)]
private def module (fns : List Json) : Json :=
  Json.mkObj [("node_type", .str "Module"), ("body", Json.arr fns.toArray)]

-- `producer` returns a list[int]; `consumer` returns `producer()`, so it too is list[int]
-- (the type flows across the call, resolved by the module fixpoint).
#guard
  let producer := funcDef "producer" [ret (listOf [const (.num 1)])]
  let consumer := funcDef "consumer" [ret (call (name "producer") [])]
  let (sigs, _) := collectSigs (module [producer, consumer])
  sigs.get? "consumer" == some (.list .int)

/-! ### P2b — an argument's type flows to an unannotated parameter -/

private def funcDefP (fname : String) (params : List String) (body : List Json) : Json :=
  let args := params.toArray.map fun p => Json.mkObj [("arg", .str p), ("annotation", Json.null)]
  Json.mkObj [("node_type", .str "FunctionDef"), ("name", .str fname),
    ("args", Json.mkObj [("args", Json.arr args)]), ("body", Json.arr body.toArray)]
private def exprS (v : Json) : Json := Json.mkObj [("node_type", .str "Expr"), ("value", v)]

-- `caller` calls `sink(5)`; `sink`'s unannotated param `x` is refined to `int`.
#guard
  let sink := funcDefP "sink" ["x"] [ret (name "x")]
  let caller := funcDefP "caller" [] [exprS (call (name "sink") [const (.num 5)])]
  let (_, params) := collectSigs (module [sink, caller])
  (params.get? "sink").getD #[] == #[PyType.int]

-- Conflicting call sites (`sink(5)` and `sink("s")`) leave the param `any` — no wrong ascription.
#guard
  let sink := funcDefP "sink" ["x"] [ret (name "x")]
  let c1 := funcDefP "c1" [] [exprS (call (name "sink") [const (.num 5)])]
  let c2 := funcDefP "c2" [] [exprS (call (name "sink") [const (.str "s")])]
  let (_, params) := collectSigs (module [sink, c1, c2])
  (params.get? "sink").getD #[] == #[PyType.any]

/-! ### P2c — a callee's parameter type flows back to a caller that passes a param through -/

-- `f` writes `d["a"] = 1` so `d : dict[str, int]`; `g(d): return f(d)` learns the same type.
#guard
  let f := funcDefP "f" ["d"]
    [assign (subscript (name "d") (const (.str "a"))) (const (.num 1)), ret (name "d")]
  let g := funcDefP "g" ["d"] [ret (call (name "f") [name "d"])]
  let (_, params) := collectSigs (module [f, g])
  (params.get? "g").getD #[] == #[.dict .str .int]

-- A chain of wrappers: `h` → `g` → `f` still types `h`'s param.
#guard
  let f := funcDefP "f" ["d"]
    [assign (subscript (name "d") (const (.str "a"))) (const (.num 1)), ret (name "d")]
  let g := funcDefP "g" ["d"] [ret (call (name "f") [name "d"])]
  let h := funcDefP "h" ["d"] [ret (call (name "g") [name "d"])]
  let (_, params) := collectSigs (module [f, g, h])
  (params.get? "h").getD #[] == #[.dict .str .int]

-- Keyword passthrough: `g(d): return f(x=d)` with `f(x)` inferred int from `x << 1`.
#guard
  let f := funcDefP "f" ["x"]
    [ret (binop "lshift" (name "x") (const (.num 1)))]
  let g := funcDefP "g" ["d"]
    [ret (Json.mkObj [("node_type", .str "Call"), ("func", name "f"),
                      ("args", Json.arr #[]),
                      ("keywords", Json.mkObj [("x", name "d")])])]
  let (_, params) := collectSigs (module [f, g])
  (params.get? "g").getD #[] == #[PyType.int]

-- Conflicting evidence (callee wants int, another call site passes str) joins to `any`.
#guard
  let f := funcDefP "f" ["x"]
    [ret (binop "lshift" (name "x") (const (.num 1)))]
  let g := funcDefP "g" ["x"] [ret (call (name "f") [name "x"])]
  let c := funcDefP "c" [] [exprS (call (name "g") [const (.str "s")])]
  let (_, params) := collectSigs (module [f, g, c])
  (params.get? "g").getD #[] == #[PyType.any]

-- Higher-order: `func(h): return h(1,2,3)` with `func(my_sum)` where `my_sum` has two params.
-- Usage types `h` as a 3-arg `.fn`; the function-value is 2-arg. Must stay callable, not `.any`.
#guard
  let my_sum := funcDefP "my_sum" ["a", "b"]
    [ret (binop "add" (name "a") (name "b"))]
  let func := funcDefP "func" ["h"]
    [ret (call (name "h") [const (.num 1), const (.num 2), const (.num 3)])]
  let site := assign (name "b") (call (name "func") [name "my_sum"])
  let (_, params) := collectSigs (module [my_sum, func, site])
  let hTy := ((params.get? "func").getD #[])[0]?
  (match hTy with | some PyType.any => false | _ => true)
    && (params.get? "my_sum").getD #[] != #[PyType.any, PyType.any]

/-! ### SSA versions a type-mutating tuple unpack (`m, d = int(m), int(d)` after string slices) -/

private def sliceNode (lo hi : Option Json) : Json :=
  Json.mkObj [("node_type", .str "Slice"),
    ("lower", lo.getD Json.null), ("upper", hi.getD Json.null), ("step", Json.null)]
private def subSlice (c : Json) (lo hi : Option Json) : Json :=
  Json.mkObj [("node_type", .str "Subscript"), ("value", c), ("slice", sliceNode lo hi)]
private def tup (elts : List Json) : Json :=
  Json.mkObj [("node_type", .str "Tuple"), ("elts", Json.arr elts.toArray)]
private def annStr : Json := Json.mkObj [("node_type", .str "Name"), ("id", .str "str")]
private def funcDefAnn (fname : String) (params : List (String × Json)) (body : List Json) : Json :=
  let args := params.toArray.map fun (p, ann) =>
    Json.mkObj [("arg", .str p), ("annotation", ann)]
  Json.mkObj [("node_type", .str "FunctionDef"), ("name", .str fname),
    ("args", Json.mkObj [("args", Json.arr args)]), ("body", Json.arr body.toArray)]

-- ValidDate shape: `m, d, y = date[:2], date[3:5], date[6:]` then `m, d = int(m), int(d)`.
-- SSA must version `m`/`d` at the `int(...)` unpack so they stay `str` then `int`, not `PyAny`.
#guard
  let date := name "date"
  let unpack1 := assign (tup [name "m", name "d", name "y"])
    (tup [subSlice date none (some (const (.num 2))),
          subSlice date (some (const (.num 3))) (some (const (.num 5))),
          subSlice date (some (const (.num 6))) none])
  let unpack2 := assign (tup [name "m", name "d"])
    (tup [call (name "int") [name "m"], call (name "int") [name "d"]])
  let fn := funcDefAnn "valid_md" [("date", annStr)] [unpack1, unpack2, ret (name "m")]
  let body := ((ssaFunction {} fn).getObjValAs? (Array Json) "body").toOption.getD #[]
  let tgt2 := (body[1]?.bind (fun s => (s.getObjVal? "target").toOption)).getD (Json.obj {})
  let ids := ((tgt2.getObjValAs? (Array Json) "elts").toOption.getD #[]).toList.filterMap
    (fun e => (e.getObjValAs? String "id").toOption)
  ids.any (·.contains "'v") && !(ids.contains "m") && !(ids.contains "d")
