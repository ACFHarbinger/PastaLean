import Mathlib
import Libraries.numpy.LinearAlgebra
import Libraries.numpy.CholeskyCore
import Libraries.scipy.LinalgLu

/-!
# `numpy.linalg.cholesky` / `scipy.linalg.cholesky` — two twins

* **Provable twin** (`pyNumpyCholeskyR`, over `ℝ`; inputs `ℚ`/`ℝ`/ints cast to `ℝ`): builds the
  symmetric matrix from the **lower** triangle (that is all LAPACK `potrf('L')`, hence numpy,
  reads), runs the exact LDLᵀ pivot test (`ldl_posDef_iff`), and either returns the verified
  `chol` factor or panics with numpy's `LinAlgError: Matrix is not positive definite`.
* **Runnable twin** (`pyNumpyCholesky`, `Float`): Cholesky–Crout loop, same lower-triangle
  convention and same error.
* `scipy.linalg.cholesky(a)` (default `lower=False`) reads the **upper** triangle and returns
  the upper factor `U` with `a = Uᵀ U`; `pyScipyCholesky`/`pyScipyCholeskyR`.
* `pyLdlField` is the square-root-free LDLᵀ over any ordered field; it is computable on `ℚ`
  (`#eval`) and is what the PD test uses.
-/

namespace Libraries.numpy

open Matrix Libraries.scipy Libraries.scipy.LU Libraries.numpy.Cholesky

/-- Symmetric matrix read from the lower triangle (numpy / LAPACK `'L'`). -/
def lowerSymm {K : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => if j ≤ i then A i j else A j i

/-- Symmetric matrix read from the upper triangle (scipy default / LAPACK `'U'`). -/
def upperSymm {K : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => if i ≤ j then A i j else A j i

theorem lowerSymm_eq {K : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (h : Aᵀ = A) :
    lowerSymm A = A := by
  ext i j
  simp only [lowerSymm, of_apply]
  split_ifs
  · rfl
  · rw [← transpose_apply A i j, h]

theorem upperSymm_eq {K : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (h : Aᵀ = A) :
    upperSymm A = A := by
  ext i j
  simp only [upperSymm, of_apply]
  split_ifs
  · rfl
  · rw [← transpose_apply A i j, h]

theorem lowerSymm_symm {K : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    (lowerSymm A)ᵀ = lowerSymm A := by
  ext i j
  simp only [lowerSymm, transpose_apply, of_apply]
  by_cases h1 : j ≤ i <;> by_cases h2 : i ≤ j <;> simp only [h1, h2, ite_true, ite_false]
  all_goals first
    | rfl
    | (rw [le_antisymm h2 h1])
    | exact absurd (le_of_lt (not_le.mp h1)) h2

/-! ## Provable twin -/

/-- `LinAlgError` message numpy raises for a non-PD input. -/
abbrev notPDMsg : String := "LinAlgError: Matrix is not positive definite"
/-- `LinAlgError` message numpy raises for a non-square input. -/
abbrev notSquareMsg : String := "LinAlgError: Last 2 dimensions of the array must be square"

/-- Exact LDLᵀ of the lower-triangle symmetric matrix: `(L, d)` as lists. Computable on `ℚ`. -/
def pyLdlField {K : Type} [Field K] [Inhabited K] (A : List (List K)) :
    List (List K) × List K :=
  if pyNumpyIsSquare A then
    let r := ldl (lowerSymm (listToMat A.length A))
    (matToList r.1, List.ofFn r.2)
  else PastaLean.pyPanic notSquareMsg

/-- Exact positive-definiteness test on `ℚ` (via the LDLᵀ pivots; see `isPosDefQ_iff`). -/
def isPosDefQ (A : List (List ℚ)) : Bool :=
  pyNumpyIsSquare A && decide (∀ i, 0 < (ldl (lowerSymm (listToMat A.length A))).2 i)

/-- `numpy.linalg.cholesky`, provable twin over `ℝ`. -/
noncomputable def pyNumpyCholeskyR {α : Type} [PyNumpyRealScalar α] (A : List (List α)) :
    List (List ℝ) :=
  let B := A.map (·.map PyNumpyRealScalar.toReal)
  if pyNumpyIsSquare B then
    let M := lowerSymm (listToMat B.length B)
    if ∀ i, 0 < (ldl M).2 i then matToList (chol M) else PastaLean.pyPanic notPDMsg
  else PastaLean.pyPanic notSquareMsg

/-- `scipy.linalg.cholesky` (`lower=False`), provable twin over `ℝ`: upper `U`, `a = Uᵀ U`. -/
noncomputable def pyScipyCholeskyR {α : Type} [PyNumpyRealScalar α] (A : List (List α)) :
    List (List ℝ) :=
  let B := A.map (·.map PyNumpyRealScalar.toReal)
  if pyNumpyIsSquare B then
    let M := upperSymm (listToMat B.length B)
    if ∀ i, 0 < (ldl M).2 i then matToList (chol M)ᵀ
    else PastaLean.pyPanic "LinAlgError: leading minor of the array is not positive definite"
  else PastaLean.pyPanic "ValueError: Expected a square matrix"

/-! ## Runnable twin (`Float`) -/

/-- Cholesky–Crout on the lower triangle: `L[j][j] = √(a_jj - Σ_k L[j][k]²)`,
`L[i][j] = (a_ij - Σ_k L[i][k] L[j][k]) / L[j][j]`. Panics like numpy when a pivot is not
`> 0` (this also catches `NaN`). -/
def cholArray (A : Array (Array Float)) : Array (Array Float) := Id.run do
  let n := A.size
  let mut L : Array (Array Float) := Array.replicate n (Array.replicate n 0.0)
  for j in [0:n] do
    let mut s := (A[j]!)[j]!
    for k in [0:j] do
      s := s - (L[j]!)[k]! * (L[j]!)[k]!
    if !(s > 0.0) then
      return PastaLean.pyPanic notPDMsg
    let ljj := Float.sqrt s
    L := L.modify j (·.set! j ljj)
    for i in [j+1:n] do
      let mut t := (A[i]!)[j]!
      for k in [0:j] do
        t := t - (L[i]!)[k]! * (L[j]!)[k]!
      L := L.modify i (·.set! j (t / ljj))
  return L

/-- `numpy.linalg.cholesky`, runnable twin. -/
def pyNumpyCholesky {α : Type} [PyNumpyScalar α] (A : List (List α)) : List (List Float) :=
  let B := A.map (·.map toFloat)
  if pyNumpyIsSquare B then
    (cholArray (B.toArray.map List.toArray)).toList.map Array.toList
  else PastaLean.pyPanic notSquareMsg

/-- `scipy.linalg.cholesky` (`lower=False`), runnable twin: factor the transpose's lower
triangle (= `a`'s upper triangle) and transpose back. -/
def pyScipyCholesky {α : Type} [PyNumpyScalar α] (A : List (List α)) : List (List Float) :=
  let B := A.map (·.map toFloat)
  if pyNumpyIsSquare B then
    let n := B.length
    let Bt := (List.range n).map fun c => B.map fun row => row.getD c 0.0
    let L := (cholArray (Bt.toArray.map List.toArray)).toList.map Array.toList
    (List.range n).map fun c => L.map fun row => row.getD c 0.0
  else PastaLean.pyPanic "ValueError: Expected a square matrix"

/-! ## List-level theorems -/

section Theorems

theorem matmul_matToList_real {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) :
    pyNumpyMatmul (γ := ℝ) (matToList M) (matToList N) = matToList (M * N) := by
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
  have hcast : (PyNumpyJoin.castL (α := ℝ) (β := ℝ) : ℝ → ℝ) = id := rfl
  have hcastR : (PyNumpyJoin.castR (α := ℝ) (β := ℝ) : ℝ → ℝ) = id := rfl
  have hidM : List.map (List.map (id : ℝ → ℝ)) (matToList M) = matToList M := by simp
  have hidN : List.map (List.map (id : ℝ → ℝ)) (matToList N) = matToList N := by simp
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

/-- `np.transpose` on `ℝ` lists is Mathlib's transpose. -/
theorem transpose_matToList_real {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    pyNumpyTranspose (γ := ℝ) (matToList M) = matToList Mᵀ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [pyNumpyTranspose, matToList, pyNumpyIsRectangular, pyNumpyCols]
  have hneM : matToList M ≠ [] := by
    intro h; have := matToList_length M; rw [h] at this; simp at this; omega
  unfold pyNumpyTranspose
  rw [isRectangular_of _ n (matToList_rect M)]
  simp only [ite_true]
  rw [cols_of _ n hneM (matToList_rect M)]
  have hid : pyNumpyArrayOver (γ := ℝ) (matToList M) = matToList M := by
    have : (PyNumpyCompute.cast (α := ℝ) (γ := ℝ)) = id := rfl
    simp [pyNumpyArrayOver, this]
  rw [hid]
  apply List.ext_getElem (by simp [matToList])
  intro c h1 h2
  simp only [List.getElem_map, List.getElem_range, matToList, List.getElem_ofFn]
  apply List.ext_getElem (by simp)
  intro k h3 h4
  simp at h1 h4
  simp [List.getD_eq_getElem?_getD, h1]

/-- The matrix `pyNumpyCholeskyR` factors, for `ℝ` input. -/
noncomputable def cholInput (A : List (List ℝ)) : Matrix (Fin A.length) (Fin A.length) ℝ :=
  lowerSymm (listToMat A.length A)

theorem map_toReal_id (A : List (List ℝ)) :
    A.map (·.map (PyNumpyRealScalar.toReal (α := ℝ))) = A := by
  have : (PyNumpyRealScalar.toReal (α := ℝ)) = id := rfl
  simp [this]

/-- **Positive-definite input**: `pyNumpyCholeskyR` returns the verified factor. -/
theorem pyNumpyCholeskyR_of_posDef (A : List (List ℝ)) (hsq : pyNumpyIsSquare A = true)
    (hpd : (cholInput A).PosDef) : pyNumpyCholeskyR A = matToList (chol (cholInput A)) := by
  have hp := (ldl_posDef_iff _).mp hpd
  unfold pyNumpyCholeskyR
  rw [map_toReal_id]
  simp only [hsq, ite_true]
  exact ite_cond_eq_true _ _ (eq_true hp.2)

/-- **Non-PD input** raises numpy's `LinAlgError` (as `pyPanic`). -/
theorem pyNumpyCholeskyR_of_not_posDef (A : List (List ℝ)) (hsq : pyNumpyIsSquare A = true)
    (hpd : ¬ (cholInput A).PosDef) : pyNumpyCholeskyR A = PastaLean.pyPanic notPDMsg := by
  have hs : (cholInput A)ᵀ = cholInput A := lowerSymm_symm _
  have hn : ¬ ∀ i, 0 < (ldl (cholInput A)).2 i := fun h => hpd ((ldl_posDef_iff _).mpr ⟨hs, h⟩)
  unfold pyNumpyCholeskyR
  rw [map_toReal_id]
  simp only [hsq, ite_true]
  exact ite_cond_eq_false _ _ (eq_false hn)

/-- **List-level Cholesky**: for symmetric positive-definite `a`,
`l = cholesky(a)` satisfies `l @ l.T == a`, `l` is lower-triangular with positive diagonal. -/
theorem pyNumpyCholeskyR_spec (A : List (List ℝ)) (hsq : pyNumpyIsSquare A = true)
    (hpd : (listToMat A.length A).PosDef) :
    pyNumpyMatmul (γ := ℝ) (pyNumpyCholeskyR A) (pyNumpyTranspose (γ := ℝ) (pyNumpyCholeskyR A))
      = A ∧
    (∀ i j : Fin A.length, i < j → ((pyNumpyCholeskyR A).getD i []).getD j 0 = 0) ∧
    (∀ i : Fin A.length, 0 < ((pyNumpyCholeskyR A).getD i []).getD i 0) := by
  have hci : cholInput A = listToMat A.length A := lowerSymm_eq _ (symm_of_posDef hpd)
  have hpd' : (cholInput A).PosDef := hci ▸ hpd
  rw [pyNumpyCholeskyR_of_posDef A hsq hpd']
  obtain ⟨h1, h2, h3⟩ := chol_spec _ hpd'
  refine ⟨?_, fun i j hij => ?_, fun i => ?_⟩
  · rw [transpose_matToList_real, matmul_matToList_real, ← h1, hci,
      matToList_listToMat A (square_rows A hsq)]
  · simp [matToList, List.getD_eq_getElem?_getD, h2 hij]
  · simpa [matToList, List.getD_eq_getElem?_getD] using h3 i

/-- `isPosDefQ` is exactly Mathlib's `PosDef` of the lower-triangle symmetric matrix. -/
theorem isPosDefQ_iff (A : List (List ℚ)) (hsq : pyNumpyIsSquare A = true) :
    isPosDefQ A = true ↔ (lowerSymm (listToMat A.length A)).PosDef := by
  have hs := lowerSymm_symm (listToMat A.length A)
  rw [ldl_posDef_iff]
  simp [isPosDefQ, hsq, hs]

/-- Any scalar input (`ℚ`, ints, …) is first cast to `ℝ`. -/
theorem pyNumpyCholeskyR_cast {α : Type} [PyNumpyRealScalar α] (A : List (List α)) :
    pyNumpyCholeskyR A = pyNumpyCholeskyR (A.map (·.map PyNumpyRealScalar.toReal) : List (List ℝ)) := by
  conv_rhs => unfold pyNumpyCholeskyR; rw [map_toReal_id]
  rfl

end Theorems

end Libraries.numpy
