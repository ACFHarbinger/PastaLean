# Syntax & codegen gaps — TODO

Found by a "kitchen sink" stress test (a huge Python file mixing everything). Two kinds of gap.

## A. Accepted-but-miscompiled (the dangerous ones)

The transpiler **accepts** these and emits Lean, but the Lean **fails to compile** — so they are
NOT caught by the best-effort fallback (which only degrades node-level / backend-level *transpile*
failures, not compile failures). These should either be supported or made to degrade.

- [ ] **Complex numbers** — `complex(x, y)`, `.real`, `.imag` → `Unknown identifier complex`.

## B. Detected-unsupported (already degrade cleanly to `pyUnsupported` placeholders)

Best-effort already contains these — they become no-op placeholders and don't break the file.
Listed here as eventual real-support targets.

- [ ] generators / `yield`
- [ ] `async def` / `await`
- [ ] `with` statements for modelled-library file objects (`open` / `json.load` of a file) —
      the statement itself now lowers (see Done); `open` is still a foreign builtin.
- [ ] walrus in a lambda (`lambda: (x := e)`) — the lambda would have to become a statement block.
- [ ] foreign stdlib libs with no shim: `logging`, `os`, `sys`, `threading`, `csv`, `asyncio`.
      `json`, `datetime`, `collections`, `itertools`, `re`, `hashlib`, and `random` ship under
      `Libraries/` and are supported imports.

(`match` statements already work — not a gap.)

## Done
- [x] **User exception classes** — `class MyError(ValueError)` registers in `pyUserExcParent`;
      `except ValueError` catches it via `pyKindIsA` (`PastaLean/PyAPI/Core.lean`, ClassDef skip,
      `example_scripts/commands/user_exceptions.py`).
- [x] **Raising lambdas** — a lambda whose body raises is an action (`Unit → PyExcept _`);
      calling it awaits (`example_scripts/commands/lambda_raises.py`).
- [x] **`self._tz is not None` narrowing** — `tz: TZ = None` is `Option TZ`; method calls on the
      attribute unwrap (`example_scripts/commands/attr_none_narrow.py`).
- [x] **`count([])` at `Optional[list]`** — list literals are wrapped `some []`; `CoeHead (List α)
      (Option (List α))` covers typed lists (`example_scripts/commands/optional_list_literal.py`).
- [x] **`try`/`except` whose body `return`s a value** — a try whose every statement is `return`/
      `raise` is nested as `tryExceptTerm` so those `return`s are `pure` of the inner `do`
      (`Exceptions.lean`). A try that does work and then returns still splices `try`/`catch` as
      doElems (mvcgen/`ExceptT`). Mixed return/fallthrough is unchanged.
- [x] **`*args` / `**kwargs`** — bound as `List` / `Std.HashMap String _` (`functionArgInfos`);
      calls packed in `packVariadicCalls` (`PyGens/Transform/Variadic.lean`). `f(*xs)` and `f(**d)`
      are absorbed when they target those parameters. `*xs` that would fill positional params is
      left unpacked (runtime splat into `a, *rest`).
- [x] **walrus `:=` (`NamedExpr`)** — hoisted when the expression runs once unconditionally;
      `and`/`or` tests, `while (x := e)`, `if`-expression branches, and comprehensions unfold so
      the assignment runs at its real (short-circuit / per-iteration) position
      (`PastaLean/PyGens/Transform/Desugar.lean`). Both twins. A walrus in a lambda is still
      refused.
- [x] **`global` / `nonlocal`** — read-only `global` is a no-op (module-level Lean def);
      mutating `global` is threaded through the module call graph like `nonlocal`
      (`threadModuleGlobals`). Nested `nonlocal` already went through closure conversion.
      A mutating `global` on a class method, or a top-level call (outside `main`) of a
      function that mutates a global, is still a loud refusal.
- [x] **`with` statements** — desugar to `mgr.__enter__()` + `try`/`finally mgr.__exit__(None,
      None, None)` (`unfoldWith`). User / library classes that define those methods work.
      File-like `open()` is still a missing builtin (see B).
- [x] **Tuple-unpack in a comprehension over `zip` of float lists** — `sum(a*b for a,b in zip(xs,ys))`
      used to ascribe the unpacked pair as `ℚ × ℚ` over a run-twin `List (Float × Float)` iterable.
      `_pair_ty` is now lowered through `pyTypeSyntax?` (`PastaLean/PyGens/UseCases/ListComp.lean`),
      so the prove twin ascribes `ℚ × ℚ` (over `List Rat`) and the run twin `Float × Float` (over
      `List Float`). Without that ascription the body `a *ₚ b` would pin `ℤ × ℤ`. Regression:
      `example_scripts/commands/zip_float_sum.py`.
- [x] **Dunder operator with a non-self return type** — `def __add__(self, other: float) -> float` was
      forced into `PyHAdd C C C` because `functionReturnTypeSyntax?` leaves `float` unascribed in exact
      mode and the instance treated that as the class. Instances now honour declared argument and
      return types (`dunderResultType` in `PastaLean/PyGens/UseCases/ClassDef.lean`). Regression:
      `example_scripts/commands/dunder_float_add.py`.
- [x] **`scipy.integrate.odeint`** — implemented as a fixed-step RK4 integrator
      (`Libraries/scipy/ScipyDef.lean` `pyScipyOdeint`); `np.linspace` made polymorphic so
      integer bounds (`np.linspace(0, 100, n)`) work. A full ODE simulation now transpiles,
      compiles, and runs (matching real SciPy to display precision).
- [x] **f-string format specs `:.Nf`** — `f"{x:.2f}"` now lowers to `pyFormatSpec`/`pyFixedFloat`
      (`PastaLean/PyAPI/PyPrint.lean`); `node_visitor` captures a constant `format_spec`,
      `joinedInterpTerm` (CallExpr.lean) wraps the value. Other specs fall back to default render.
- [x] **Auto-avoid Mathlib name clashes** — every command-mode module (with or without `main`) is
      wrapped in `namespace PastaLean.User.Root` (`src/transpile/driver.py`), so top-level defs like
      `normalize`/`det` do not collide with Mathlib at `_root_`. Cross-file imports still resolve:
      both files enter the same namespace, so after `import Other` a `from other import f` stays
      unqualified. (PastaBench rewrites the placeholder to a per-problem namespace.) Regression:
      `example_scripts/commands/mathlib_names_nolib.py`; `example_scripts/imports/mathlib_module.py`
      plus `importer.py`.
- [x] **numpy 2-D indexing** — `a[i,j]` / `a[:,j]` (column) / `a[i,:]` (row) on `List (List _)`
      (`PastaLean/PyGens/Core/Subscript.lean`, Tuple-slice branch).
- [x] **Best-effort now degrades *backend* failures too.** Previously a `with` statement (which
      `node_visitor` emits IR for but the Lean backend has no generator for) crashed the whole
      transpile even in best-effort. `src/transpile/driver.py` now catches a per-top-level-statement backend
      failure in best-effort mode and emits a `pyUnsupported` placeholder
      (`_backend_placeholder_command`) instead of aborting.
