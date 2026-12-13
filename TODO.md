# TODO

Open work, newest concerns first within each section. Delete an item when it is done; add one when
something is found to be missing.

## Refute (counterexample search)

Roadmap (from the CrossHair / search-based testing / hybrid fuzzing research). Done: coverage-guided
search over an instrumented copy (`Coverage.lean`, `Instrument.lean`, `PyArb.mutate`, branch distance +
operand splicing), `partial def`s instrumented as unsafe copies (one mutual block), distances for floats,
list `==`, set `==`, list/`HashMap`/`PySet` membership, `Nat.ble`/`Int.decLe`, `%` (`distModEq`), and
`≠`; operand `let`-binding so a distance thunk does not re-evaluate the decision; guard-directed
generation (`sorted`, ranges `a < x < b`, nonempty / `len ≥ n`, membership constants); plateau solving (`solvePlateau`: the
closest inputs to unreached branches keep their shape, `grind` solves their integer leaves),
input-to-state splicing (operands filed per branch; new-coverage and closest-yet inputs queue splices,
`CovState.pending`) and `taste?` proving obligations no witness violates (`tasteProves`, also in
`refute?`/`#refute`). Next:
- **SMT step (`--smt`, `Refute/Smt.lean`, `docs/smt.md`)**: off by default. Keep one solver process
  alive per backend (`push`/`pop`) instead of a spawn per query (~80 ms of the ~90 ms median); translate
  `List Int` binders as SMT sequences (cvc5 `Seq`) so list-shaped obligations get models too; `str(n)` /
  `int(s)` (`str.from_int`/`str.to_int` with Python's sign rules). `unsat` is never used: a proof needs
  lean-smt (prototype `PastaSmt/`, worktree only, not merged).
- **Plateau solving mid-search.** Seeds are solved after the search ends; feeding solved seeds back
  into the running loop (corpus) would let it continue from them. Seeds with no integer leaf (strings,
  booleans) are skipped: solve string leaves too (length constraints first).
- **Aggregate properties beyond loops.** Branches in a loop get "every hit goes this way" goals (summed
  distance), which solved `find_5_times`; a property over a whole collection with no branch per element
  (`sorted(xs) == xs`, a `sum`) still has only the final comparison's distance.
- **Structurally/well-founded recursive definitions** are still called uninstrumented (their compiled
  code is not in the environment); only `partial` ones are copied.
- **Choice-sequence shrinking and mutation** (Hypothesis/Zest): one representation for generate,
  mutate and shrink.
- **Mutation benchmark** (`PastaBench/pbt_bench/mutants.py`): the main measure from now on — kill rate
  over mutants whose contract a test input violates (55/57 at 80 problems × 2; was 58/58), and originals
  refuted (0/80, was 5/80). The two misses (`FindTriangularSumOfAnArray`, `MaskingPersonalInformation`)
  ran out the 30s budget; neither contract was in the gap set. `ValidDate`'s slicing type errors were
  SSA on a type-mutating tuple unpack (`TypeInfer/Solve/SSA.lean`).
- **Crossover** (`PyArb.crossover`, used by the coverage search) solved a conjunction no single branch
  steers toward (`FileNameCheck`: three digits AND a valid name → `'b207.exe'`); structures other than
  strings, lists and tuples still use the default (keep the first value).
- **PastaBench solutions with no contracts** (5 of 464, so refute cannot test them): `IntToMiniRoman`,
  `ArmstrongNumber`, `MinimumSumOfFourDigitNumberAfterSplittingDigits`,
  `NumberOfSmoothDescentPeriodsOfAStock`, `TakingMaximumEnergyFromTheMysticDungeon`.
- **Held-out evaluation**: `PastaBench/pbt_bench/heldout.py` (CrossHair's own examples). Misses:
  `getattr` with a computed name, contracts on methods (`__eq__` with `self` symbolic) and `abc.ABC`
  bases, aliasing inputs (the same list twice; value semantics cannot express it).
- **Per-type compilation of the search.** `evalExpr` specialises `runSearch`/`checkIO` to each binder
  type, which costs up to seconds per obligation for heavy instances (the `taste?` pre-check now passes
  `plainStrategy` so it compiles only the small loop). Running the precompiled generic code instead
  (`@[nospecialize]`, or the instance behind a `@[noinline]` call) made generators miss the
  per-search pools (`ctorPool`): the unspecialised path apparently reads a different copy of the
  `initialize`d refs. Find out which copy each path reads; with one shared copy the search could skip
  per-type compilation entirely.

- **Relational inputs.** Binders are drawn independently, except that a binder replays the previous
  one's random state a fifth of the time (equal values of one type), dates/timedeltas derive from
  constructor literals, and dict keys from pool strings. Still open: a list and a valid index into it,
  a value derived from another by an operation (`b == a + 1`), relations across different types,
  `x in ys` when both are binders (membership constants in a guard are drawn already).
- **Plausible coverage.** Plausible is the primary engine; obligations it cannot take (no runnable
  `Decidable`, no `PyArb` for a binder type) fall back to the enumeration/random search. Give every
  input type a `PyArb` (user classes get generated instances already; check `PyAny`, nested dicts,
  sets, tuples) so the fallback is only for per-case deadlines.
- **Cancelling a stuck evaluation.** Both engines have per-case deadlines (`runPlausible` watches
  Plausible's latest draws, `runSearch` the case in flight) and report the input as non-terminating, but
  the evaluation keeps its thread until the driver restarts the backend (`busy`; ~3 s per restart, and
  a chunk cut off at Plausible's deadline counts too). A fuel-bounded twin would make runs cancellable.
- **Stdin mode input generation** is still Python-side (`src/refute/stdin.py`); move it to Lean.
- **`taste?` pre-check cost**: PALC went ~89 s → ~120 s with the grind pre-check (now ~117 s, with
  Plausible off in the pre-check); tune its budget.
- **`assert` in the runnable twin**: dropped, so `pastalean run` ignores a failing assert that CPython
  raises on. A pure runtime check is erased as dead code (`let _ := check x`), so it must travel as a
  value (`PyExcept`); refute does this only for the helpers its preconditions call (`_asserts_raise`).

## Libraries

- **numpy/scipy `lstsq` / `pinv`**: LU-based `det`/`inv`/`solve` (any square size) and rectangular
  `lu` now ship; the next factorization consumers for DLT/homography are least squares and the
  pseudoinverse (`A⁺` from SVD / normal equations).
- **`zoneinfo`**: `ZoneInfo("America/New_York")` via `Std.Time`'s tz database. Needs `datetime`'s
  time zone to become "offset at an instant" (a `tzinfo` with rules), `utcoffset(dt)`/`tzname(dt)`
  taking the datetime, `fold` for ambiguous local times, and an opaque rules value in the provable twin.
  Naive `fromtimestamp`/`date.fromtimestamp` still use the current local offset, not the historical
  zone at that instant.
- **`json`**: `cls`; `NaN`/`Infinity` (floats are exact rationals; reals with infinities are not
  modelled). Typed `dict[K, V]` (`Std.HashMap`) still dumps out of insertion order; dict literals and
  `PyAny.dict` keep it.
- **`re`**: Unicode classes beyond ASCII; `re.error` details; a named function as `sub`/`subn` `repl`
  (lambdas are stamped `Match → String`; a `def` used as `repl` does not get `Match` ascribed).
- Class-library declarations (`Libraries/datetime/Mapping.lean`) are JSON written by hand-maintained
  tooling; a checker that they agree with the Lean signatures would catch drift.
- **`defaultdict`/`Counter.pop(missing)`** without a default returns the factory value instead of
  raising `KeyError` (CPython raises; the PyAPI `HashMap` pop now does too).

## Translator

- **Mutating a container's elements through a loop variable** (`for ls in lists: ls.append(42)`) does
  not write back under value semantics (refute reports it as `FIDELITY_BUG`).
- **`getattr(obj, computed_name)`** is not translated (dispatch over the class's method names).

- **`map(lambda: boom(), xs)`** of a raising lambda is still a pure `pyMap`, not an awaited `mapM`.
  Direct calls (`f = lambda: boom(); f()` and `(lambda: boom())()`) now await.

- **Unannotated `tz=None`** on `__init__` still types the field `Option ClassName` (the recursive-node
  heuristic). `tz: TZ = None` is `Option TZ` and `self._tz.f()` after `is not None` unwraps.

- **`str(e)` of a caught exception** is `"{kind}: {msg}"` (`MyError: mine`); CPython's `str(e)` is
  the message only. `except` matching is by kind and is correct.

- **Track M `ExceptT` vs `PyProofM` callees** (`nearest_neighbour.py`): a contracted `try`/`for` with
  `Invariant` is `ExceptT PyException Id` while a raising helper is `PyProofM`, so `mapM` fails to
  compile. PALC still fails this file.

- **Insertion-ordered dicts**: typed `dict[K, V]` is `Std.HashMap`, so iteration order differs from
  CPython; boxed (`PyAny`) dicts already keep insertion order.
