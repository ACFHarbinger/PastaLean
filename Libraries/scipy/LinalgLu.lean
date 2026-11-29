import Mathlib
import Libraries.numpy.LinearAlgebra
import Libraries.scipy.LUCore
import Libraries.scipy.LURect
import Libraries.scipy.ScipyDef

/-!
# `scipy.linalg.lu` — two twins

* **Provable twin** (`pyLuField`, any linearly ordered field, so `ℚ`/`ℝ`): converts the
  `List (List K)` to a Mathlib `Matrix (Fin n) (Fin n) K`, runs the verified recursive
  algorithm `Libraries.scipy.LU.lu` with partial pivoting, converts back. Its correctness
  theorems are in `LUCore` (Matrix level) and below (List level, against `pyNumpyMatmul`).
* **Runnable twin** (`luArray`, generic over `PyLuScalar`, instantiated at `Float`): the usual
  in-place Doolittle loop on `Array (Array γ)`, as LAPACK `getf2` does it.

Both follow scipy's convention `A = P @ L @ U` and its pivot choice (first row of largest
`|a i k|`), and both set a multiplier to `0` when the pivot is exactly `0` (the column is then
already zero under partial pivoting — LAPACK skips the scaling in that case too).

There is **no proof** that the runnable twin equals the provable one (that would be the
twin-refinement theorem PastaLean does not have yet); instead `luArray` is generic, and the
test file checks `luArray (γ := ℚ) = pyLuField` on examples by `#guard`.
-/

namespace Libraries.scipy

open Matrix Equiv Libraries.scipy.LU

/-! ## List ↔ Matrix bridge -/

/-- Read a list-of-rows as an `n × n` matrix (missing entries read as `0`). -/
def listToMat {K : Type*} [Zero K] (n : ℕ) (A : List (List K)) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => (A.getD i []).getD j 0

/-- Read a list-of-rows as an `m × n` matrix (missing entries read as `0`). -/
def listToMatRect {K : Type*} [Zero K] (m n : ℕ) (A : List (List K)) :
    Matrix (Fin m) (Fin n) K :=
  Matrix.of fun i j => (A.getD i []).getD j 0

/-- Write a matrix as a list of rows. -/
def matToList {K : Type*} {n : ℕ} (M : Matrix (Fin n) (Fin n) K) : List (List K) :=
  List.ofFn fun i => List.ofFn (M i)

/-- Write a rectangular matrix as a list of rows. -/
def matToListRect {K : Type*} {m n : ℕ} (M : Matrix (Fin m) (Fin n) K) : List (List K) :=
  List.ofFn fun i => List.ofFn (M i)

/-! ## Provable twin -/

/-- The verified LU, scipy convention: returns `(P, L, U)` with `A = P @ L @ U`. -/
def pyLuField {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Inhabited K]
    (A : List (List K)) : List (List K) × List (List K) × List (List K) :=
  if Libraries.numpy.pyNumpyIsSquare A then
    let r := lu (PivotRule.partialPivot K) (listToMat A.length A)
    (matToList ((r.1⁻¹).permMatrix K), matToList r.2.1, matToList r.2.2)
  else if Libraries.numpy.pyNumpyIsRectangular A then
    let m := A.length
    let n := Libraries.numpy.pyNumpyCols A
    let r := luRect (PivotRule.partialPivot K) (listToMatRect m n A)
    (matToListRect ((r.perm⁻¹).permMatrix K), matToListRect r.L, matToListRect r.U)
  else
    PastaLean.pyPanic "ValueError: lu() expects a rectangular matrix"

/-! ## Runnable twin -/

/-- The scalar operations the array LU needs. `Float` is not a Mathlib `Field`, so (like
`PyOdeScalar`) we bundle just the operations. -/
class PyLuScalar (γ : Type) where
  zero : γ
  one : γ
  sub : γ → γ → γ
  mul : γ → γ → γ
  div : γ → γ → γ
  absLt : γ → γ → Bool   -- `|x| < |y|`
  isZero : γ → Bool

instance : PyLuScalar Float :=
  ⟨0.0, 1.0, (· - ·), (· * ·), (· / ·), fun x y => x.abs < y.abs, (· == 0.0)⟩

instance : PyLuScalar ℚ :=
  ⟨0, 1, (· - ·), (· * ·), (· / ·), fun x y => decide (|x| < |y|), fun x => decide (x = 0)⟩

/-- In-place Doolittle LU with partial pivoting on an `n × n` array. Returns `(perm, L, U)`
where row `i` of `P_ours A` is row `perm[i]` of `A`. -/
def luArray {γ : Type} [PyLuScalar γ] [Inhabited γ] (A : Array (Array γ)) :
    Array Nat × Array (Array γ) × Array (Array γ) := Id.run do
  let n := A.size
  let z := PyLuScalar.zero (γ := γ)
  let mut U := A
  let mut L : Array (Array γ) := Array.replicate n (Array.replicate n z)
  let mut perm : Array Nat := Array.range n
  for k in [0:n] do
    -- pivot search: first row of largest |U[i][k]|, i ≥ k
    let mut p := k
    for i in [k+1:n] do
      if PyLuScalar.absLt ((U[p]!)[k]!) ((U[i]!)[k]!) then p := i
    if p != k then
      U := U.swapIfInBounds k p
      L := L.swapIfInBounds k p
      perm := perm.swapIfInBounds k p
    let a := (U[k]!)[k]!
    for i in [k+1:n] do
      let m := if PyLuScalar.isZero a then z else PyLuScalar.div ((U[i]!)[k]!) a
      L := L.modify i (·.set! k m)
      let rk := U[k]!
      U := U.modify i fun row => Id.run do
        let mut row := row.set! k z
        for j in [k+1:n] do
          row := row.set! j (PyLuScalar.sub (row[j]!) (PyLuScalar.mul m (rk[j]!)))
        return row
  for i in [0:n] do
    L := L.modify i (·.set! i (PyLuScalar.one (γ := γ)))
  return (perm, L, U)

/-- Runnable twin in scipy's output form `(P, L, U)` as lists. -/
def pyLuArrayLists {γ : Type} [PyLuScalar γ] [Inhabited γ] (A : List (List γ)) :
    List (List γ) × List (List γ) × List (List γ) :=
  if Libraries.numpy.pyNumpyIsSquare A then
    let (perm, L, U) := luArray (A.toArray.map List.toArray)
    let n := A.length
    -- scipy's P: P[r][i] = 1 iff perm[i] = r
    let P := (List.range n).map fun r => (List.range n).map fun i =>
      if perm[i]! == r then PyLuScalar.one else PyLuScalar.zero
    (P, L.toList.map Array.toList, U.toList.map Array.toList)
  else
    PastaLean.pyPanic "ValueError: lu() expects a square matrix"

/-! ## Dispatch: one Python name, two twins -/

/-- Which LU implementation a compute field uses. -/
class PyLinalgLu (γ : Type) where
  lu : List (List γ) → List (List γ) × List (List γ) × List (List γ)

/-- Provable twin for every ordered field (`ℚ`, `ℝ`). -/
instance (priority := low) {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Inhabited K] : PyLinalgLu K := ⟨pyLuField⟩

/-- Runnable twin for `Float`. -/
instance : PyLinalgLu Float := ⟨pyLuArrayLists⟩

/-- `scipy.linalg.lu(a)` → `(p, l, u)` with `a = p @ l @ u`. -/
def pyScipyLinalgLu {α γ : Type} [PyScipyCompute α γ] [PyLinalgLu γ] (m : List (List α)) :
    List (List γ) × List (List γ) × List (List γ) :=
  PyLinalgLu.lu (m.map (fun row => row.map PyScipyCompute.cast))

/-! ## LU-based det, inv, solve (provable, over an ordered field) -/

/-- `det A = sign σ * ∏ diag U`, from the verified factorization. -/
def pyLuDetField {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Inhabited K]
    (A : List (List K)) : K :=
  if Libraries.numpy.pyNumpyIsSquare A then
    let r := lu (PivotRule.partialPivot K) (listToMat A.length A)
    (Perm.sign r.1 : K) * ∏ i, r.2.2 i i
  else
    PastaLean.pyPanic "ValueError: det() expects a square matrix"

/-- Solve `A x = b` by forward/back substitution on the LU factors. -/
def pyLuSolveField {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Inhabited K]
    (A : List (List K)) (b : List K) : List K :=
  if Libraries.numpy.pyNumpyIsSquare A then
    let n := A.length
    let x := luSolve (PivotRule.partialPivot K) (listToMat n A) (fun i => (b.getD i 0))
    List.ofFn x
  else
    PastaLean.pyPanic "ValueError: solve() expects a square matrix"

/-- Inverse via one solve per column of the identity. -/
def pyLuInvField {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Inhabited K]
    (A : List (List K)) : List (List K) :=
  if Libraries.numpy.pyNumpyIsSquare A then
    matToList (luInv (PivotRule.partialPivot K) (listToMat A.length A))
  else
    PastaLean.pyPanic "ValueError: inv() expects a square matrix"

/-! ## Rectangular runnable twin -/

/-- In-place LU for an `m × n` array. `k = min m n`; `L` is `m × k`, `U` is `k × n`. -/
def luArrayRect {γ : Type} [PyLuScalar γ] [Inhabited γ] (A : Array (Array γ)) :
    Array Nat × Array (Array γ) × Array (Array γ) := Id.run do
  let m := A.size
  let n := if m = 0 then 0 else (A[0]!).size
  let k := min m n
  let z := PyLuScalar.zero (γ := γ)
  let mut U := A
  let mut L : Array (Array γ) := Array.replicate m (Array.replicate k z)
  let mut perm : Array Nat := Array.range m
  for col in [0:k] do
    let mut p := col
    for i in [col+1:m] do
      if PyLuScalar.absLt ((U[p]!)[col]!) ((U[i]!)[col]!) then p := i
    if p != col then
      U := U.swapIfInBounds col p
      L := L.swapIfInBounds col p
      perm := perm.swapIfInBounds col p
    let a := (U[col]!)[col]!
    for i in [col+1:m] do
      let mult := if PyLuScalar.isZero a then z else PyLuScalar.div ((U[i]!)[col]!) a
      L := L.modify i (·.set! col mult)
      let rk := U[col]!
      U := U.modify i fun row => Id.run do
        let mut row := row.set! col z
        for j in [col+1:n] do
          row := row.set! j (PyLuScalar.sub (row[j]!) (PyLuScalar.mul mult (rk[j]!)))
        return row
  for i in [0:k] do
    L := L.modify i (·.set! i (PyLuScalar.one (γ := γ)))
  let Uout := (List.range k).toArray.map fun i =>
    (List.range n).toArray.map fun j => (U[i]!)[j]!
  return (perm, L, Uout)

/-- Runnable rectangular LU in scipy's `(P, L, U)` list form. -/
def pyLuArrayRectLists {γ : Type} [PyLuScalar γ] [Inhabited γ] (A : List (List γ)) :
    List (List γ) × List (List γ) × List (List γ) :=
  if Libraries.numpy.pyNumpyIsRectangular A then
    let (perm, L, U) := luArrayRect (A.toArray.map List.toArray)
    let m := A.length
    let P := (List.range m).map fun r => (List.range m).map fun i =>
      if perm[i]! == r then PyLuScalar.one else PyLuScalar.zero
    (P, L.toList.map Array.toList, U.toList.map Array.toList)
  else
    PastaLean.pyPanic "ValueError: lu() expects a rectangular matrix"

/-! ## List-level correctness of the provable twin -/

section Theorems

open Libraries.numpy

theorem matToList_length {K : Type*} {n : ℕ} (M : Matrix (Fin n) (Fin n) K) :
    (matToList M).length = n := by simp [matToList]

theorem matToList_rect {K : Type*} {n : ℕ} (M : Matrix (Fin n) (Fin n) K) :
    ∀ row ∈ matToList M, row.length = n := by
  intro row h
  simp only [matToList, List.mem_ofFn] at h
  obtain ⟨i, rfl⟩ := h
  simp

theorem isRectangular_of {α : Type*} (m : List (List α)) (k : ℕ)
    (h : ∀ row ∈ m, row.length = k) : pyNumpyIsRectangular m = true := by
  cases m with
  | nil => rfl
  | cons r rs =>
    simp only [pyNumpyIsRectangular, List.all_eq_true, decide_eq_true_eq]
    intro x hx
    rw [h x (List.mem_cons_of_mem _ hx), h r List.mem_cons_self]

theorem cols_of {α : Type*} (m : List (List α)) (k : ℕ) (hne : m ≠ [])
    (h : ∀ row ∈ m, row.length = k) : pyNumpyCols m = k := by
  cases m with
  | nil => exact absurd rfl hne
  | cons r rs => exact h r List.mem_cons_self

theorem dotField_ofFn {K : Type*} [Field K] [Inhabited K] :
    ∀ (n : ℕ) (f g : Fin n → K),
      pyNumpyDotField (List.ofFn f) (List.ofFn g) = ∑ k, f k * g k
  | 0, f, g => by simp [pyNumpyDotField]
  | n + 1, f, g => by
    rw [List.ofFn_succ, List.ofFn_succ, pyNumpyDotField, dotField_ofFn n, Fin.sum_univ_succ]

/-- `pyNumpyMatmul` on `ℚ` lists is Mathlib's matrix product. -/
theorem matmul_matToList {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℚ) :
    pyNumpyMatmul (γ := ℚ) (matToList M) (matToList N) = matToList (M * N) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [pyNumpyMatmul, matToList, pyNumpyIsRectangular, pyNumpyCols, pyNumpyRows]
  have hne : matToList N ≠ [] := by
    intro h; have := matToList_length N; rw [h] at this; simp at this; omega
  have hneM : matToList M ≠ [] := by
    intro h; have := matToList_length M; rw [h] at this; simp at this; omega
  unfold pyNumpyMatmul
  rw [isRectangular_of _ n (matToList_rect M), isRectangular_of _ n (matToList_rect N),
    cols_of _ n hneM (matToList_rect M), cols_of _ n hne (matToList_rect N)]
  simp only [pyNumpyRows, matToList_length, Bool.and_self, decide_true, ite_true]
  have hcast : (PyNumpyJoin.castL (α := ℚ) (β := ℚ) : ℚ → ℚ) = id := rfl
  have hcastR : (PyNumpyJoin.castR (α := ℚ) (β := ℚ) : ℚ → ℚ) = id := rfl
  have hidM : List.map (List.map (id : ℚ → ℚ)) (matToList M) = matToList M := by simp
  have hidN : List.map (List.map (id : ℚ → ℚ)) (matToList N) = matToList N := by simp
  simp only [hcast, hcastR]
  rw [hidM, hidN]
  have hT : ((List.range n).map fun c => (matToList N).map fun row => row.getD c 0) =
      List.ofFn fun j => List.ofFn fun k => N k j := by
    apply List.ext_getElem (by simp)
    intro c h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    apply List.ext_getElem (by simp [matToList])
    intro k h3 h4
    simp [matToList, List.getD_eq_getElem?_getD]
    simp at h2 h4
    simp [h2]
  rw [hT]
  apply List.ext_getElem (by simp [matToList])
  intro i h1 h2
  simp only [matToList, List.getElem_map, List.getElem_ofFn] at *
  apply List.ext_getElem (by simp)
  intro j h3 h4
  simp only [List.getElem_map, List.getElem_ofFn]
  rw [dotField_ofFn, Matrix.mul_apply]

/-- A square list matrix round-trips through `listToMat`. -/
theorem matToList_listToMat {K : Type*} [Zero K] (A : List (List K))
    (h : ∀ row ∈ A, row.length = A.length) : matToList (listToMat A.length A) = A := by
  apply List.ext_getElem (by simp [matToList])
  intro i h1 h2
  simp only [matToList, List.getElem_ofFn, listToMat]
  have hrow := h A[i] (List.getElem_mem _)
  apply List.ext_getElem (by simp [hrow])
  intro j h3 h4
  simp [List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by omega)]
  simp

theorem square_rows {α : Type*} (A : List (List α)) (h : pyNumpyIsSquare A = true) :
    ∀ row ∈ A, row.length = A.length := by
  cases A with
  | nil => simp
  | cons r rs =>
    simp only [pyNumpyIsSquare, pyNumpyIsRectangular, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h2.symm
    · rw [h1 x hx]; exact h2.symm

/-- **List-level correctness** of `scipy.linalg.lu` over `ℚ`: for a square input,
`p @ l @ u == a` with numpy's own `matmul`. -/
theorem pyLuField_reconstruct (A : List (List ℚ)) (h : pyNumpyIsSquare A = true) :
    pyNumpyMatmul (γ := ℚ) (pyNumpyMatmul (γ := ℚ) (pyLuField A).1 (pyLuField A).2.1)
      (pyLuField A).2.2 = A := by
  simp only [pyLuField, h, ite_true]
  rw [matmul_matToList, matmul_matToList, Matrix.mul_assoc, ← lu_scipy,
    matToList_listToMat A (square_rows A h)]

/-- List-level shape facts: `l` is unit lower-triangular, `u` upper-triangular. -/
theorem pyLuField_shape (A : List (List ℚ)) (h : pyNumpyIsSquare A = true)
    (i j : Fin A.length) :
    (i < j → ((pyLuField A).2.1.getD i []).getD j 0 = 0) ∧
    (((pyLuField A).2.1.getD i []).getD i 0 = 1) ∧
    (j < i → ((pyLuField A).2.2.getD i []).getD j 0 = 0) := by
  simp only [pyLuField, h, ite_true, matToList, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  refine ⟨fun hij => ?_, ?_, fun hij => ?_⟩
  · simp [lu_L_lower (PivotRule.partialPivot ℚ) (listToMat A.length A) (by simpa using hij)]
  · simp [lu_L_diag]
  · simp [lu_U_upper (PivotRule.partialPivot ℚ) (listToMat A.length A) hij]

/-- A list whose rows all have the list's length is square. -/
theorem isSquare_of_rows {α : Type*} (A : List (List α)) (h : ∀ row ∈ A, row.length = A.length) :
    pyNumpyIsSquare A = true := by
  cases A with
  | nil => rfl
  | cons r rs =>
    simp only [pyNumpyIsSquare, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨isRectangular_of _ _ h, (h r List.mem_cons_self).symm⟩

/-- What a translated `p, l, u = lu(a); p @ l @ u` reduces to, in exact (`ℚ`) mode. -/
theorem pyScipyLinalgLu_reconstruct (a : List (List ℚ))
    (h : ∀ row ∈ a, row.length = a.length) :
    pyNumpyMatmul (γ := ℚ) (pyNumpyMatmul (γ := ℚ) (pyScipyLinalgLu (γ := ℚ) a).1
      (pyScipyLinalgLu (γ := ℚ) a).2.1) (pyScipyLinalgLu (γ := ℚ) a).2.2 = a := by
  have hid : a.map (fun row => row.map (PyScipyCompute.cast (α := ℚ) (γ := ℚ))) = a := by
    have : (PyScipyCompute.cast (α := ℚ) (γ := ℚ)) = id := rfl
    simp [this]
  have := pyLuField_reconstruct a (isSquare_of_rows a h)
  simpa [pyScipyLinalgLu, hid, PyLinalgLu.lu] using this

/-- `pyLuDetField` is Mathlib's determinant. -/
theorem pyLuDetField_det (A : List (List ℚ)) (h : pyNumpyIsSquare A = true) :
    pyLuDetField A = (listToMat A.length A).det := by
  simp only [pyLuDetField, h, ite_true, ← lu_det]

/-- `A @ inv(A) = I` for a nonsingular square list matrix, via `luInv_mul`. -/
theorem pyLuInvField_mul (A : List (List ℚ)) (h : pyNumpyIsSquare A = true)
    (hA : (listToMat A.length A).det ≠ 0) :
    pyNumpyMatmul (γ := ℚ) A (pyLuInvField A) =
      matToList (1 : Matrix (Fin A.length) (Fin A.length) ℚ) := by
  simp only [pyLuInvField, h, ite_true]
  conv_lhs =>
    arg 1
    rw [← matToList_listToMat A (square_rows A h)]
  rw [matmul_matToList, luInv_mul (PivotRule.partialPivot ℚ) (listToMat A.length A) hA]

end Theorems

end Libraries.scipy
