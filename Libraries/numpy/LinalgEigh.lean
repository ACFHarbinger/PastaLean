import Mathlib
import Libraries.numpy.LinearAlgebra
import Libraries.numpy.EighCore
import Libraries.numpy.LinalgCholesky
import Libraries.numpy.LinalgQR

/-!
# `numpy.linalg.eigh` / `eigvalsh`, `scipy.linalg.eigh` / `eigvalsh`: twins

All four read only the **lower** triangle (numpy `UPLO='L'`, scipy `lower=True`) and return
eigenvalues in **ascending** order, with eigenvectors as the **columns** of `v`.

* **Provable twins** (`ℝ`, noncomputable, via Mathlib's spectral theorem):
  `pyNumpyEighR`, `pyNumpyEigvalshR`, `pyScipyEighR`, `pyScipyEigvalshR`.
* **Runnable twins** (`Float`): cyclic Jacobi rotations, then a stable ascending sort:
  `pyNumpyEigh`, `pyNumpyEigvalsh`, `pyScipyEigh`, `pyScipyEigvalsh`.
* **Exact certificate** on `ℚ` (`checkEigQ`): decides `A V = V diag(w)`, `VᵀV = I` and
  `w` ascending. `checkEigQ_sound` shows that a passing certificate *is* `eigvalsh(A)`.
-/

namespace Libraries.numpy

open Matrix Libraries.scipy Libraries.numpy.Eigh

theorem lowerSymm_hermitian {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : (lowerSymm M).IsHermitian := by
  unfold IsHermitian
  rw [conjTranspose_eq_transpose_of_trivial]
  exact lowerSymm_symm M

/-- The real symmetric matrix the provable twins diagonalise. -/
noncomputable def eighInput (B : List (List ℝ)) : Matrix (Fin B.length) (Fin B.length) ℝ :=
  lowerSymm (listToMat B.length B)

/-- Provable `eigh` of a real list matrix (error message `msg` if not square). -/
noncomputable def eighReal (msg : String) (B : List (List ℝ)) : List ℝ × List (List ℝ) :=
  if pyNumpyIsSquare B then
    (List.ofFn (eighW (eighInput B) (lowerSymm_hermitian _)),
     matToList (eighV (eighInput B) (lowerSymm_hermitian _)))
  else PastaLean.pyPanic msg

/-- Shared provable twin: cast to `ℝ`, then `eighReal`. -/
noncomputable def eighRWith (msg : String) {α : Type} [PyNumpyRealScalar α] (A : List (List α)) :
    List ℝ × List (List ℝ) :=
  eighReal msg (A.map (·.map PyNumpyRealScalar.toReal))

/-- `numpy.linalg.eigh(a)` → `(w, v)`, provable twin. -/
noncomputable def pyNumpyEighR {α : Type} [PyNumpyRealScalar α] (A : List (List α)) :
    List ℝ × List (List ℝ) := eighRWith notSquareMsg A
/-- `numpy.linalg.eigvalsh(a)` → `w`, provable twin. -/
noncomputable def pyNumpyEigvalshR {α : Type} [PyNumpyRealScalar α] (A : List (List α)) :
    List ℝ := (eighRWith notSquareMsg A).1
/-- `scipy.linalg.eigh(a)` → `(w, v)`, provable twin. -/
noncomputable def pyScipyEighR {α : Type} [PyNumpyRealScalar α] (A : List (List α)) :
    List ℝ × List (List ℝ) := eighRWith "ValueError: expected square matrix" A
/-- `scipy.linalg.eigvalsh(a)` → `w`, provable twin. -/
noncomputable def pyScipyEigvalshR {α : Type} [PyNumpyRealScalar α] (A : List (List α)) :
    List ℝ := (eighRWith "ValueError: expected square matrix" A).1

/-! ## Runnable twin (`Float`): cyclic Jacobi -/

/-- Cyclic Jacobi eigenvalue iteration on a symmetric `n × n` array. Returns the diagonal and
the accumulated rotations (eigenvectors as columns), unsorted. -/
def jacobiEig (A : Array (Array Float)) (n : Nat) (sweeps : Nat := 60) :
    Array Float × Array (Array Float) := Id.run do
  let mut a := A
  let mut v : Array (Array Float) :=
    (Array.range n).map fun r => (Array.range n).map fun c => if r == c then 1.0 else 0.0
  for _ in [0:sweeps] do
    let mut off := 0.0
    for p in [0:n] do
      for q in [p+1:n] do
        off := off + (a[p]!)[q]! * (a[p]!)[q]!
    if off == 0.0 then break
    for p in [0:n] do
      for q in [p+1:n] do
        let apq := (a[p]!)[q]!
        if apq != 0.0 then
          let app := (a[p]!)[p]!
          let aqq := (a[q]!)[q]!
          let theta := (aqq - app) / (2.0 * apq)
          let t := (if theta < 0.0 then -1.0 else 1.0) /
            (theta.abs + Float.sqrt (theta * theta + 1.0))
          let c := 1.0 / Float.sqrt (t * t + 1.0)
          let s := t * c
          -- columns p, q:  A ← A J
          for r in [0:n] do
            let arp := (a[r]!)[p]!
            let arq := (a[r]!)[q]!
            a := a.modify r fun row => (row.set! p (c * arp - s * arq)).set! q (s * arp + c * arq)
          -- rows p, q:  A ← Jᵀ A
          let rp := a[p]!
          let rq := a[q]!
          a := a.set! p ((Array.range n).map fun r => c * rp[r]! - s * rq[r]!)
          a := a.set! q ((Array.range n).map fun r => s * rp[r]! + c * rq[r]!)
          a := a.modify p (·.set! q 0.0)
          a := a.modify q (·.set! p 0.0)
          -- eigenvectors:  V ← V J
          for r in [0:n] do
            let vrp := (v[r]!)[p]!
            let vrq := (v[r]!)[q]!
            v := v.modify r fun row => (row.set! p (c * vrp - s * vrq)).set! q (s * vrp + c * vrq)
  return ((Array.range n).map fun i => (a[i]!)[i]!, v)

/-- Float `eigh`: symmetrise from the lower triangle, Jacobi, sort ascending (stable). -/
def eighFloat (B : List (List Float)) : List Float × List (List Float) :=
  let n := B.length
  let S : Array (Array Float) := (Array.range n).map fun i => (Array.range n).map fun j =>
    if j ≤ i then (B.getD i []).getD j 0.0 else (B.getD j []).getD i 0.0
  let (d, v) := jacobiEig S n
  let order := ((List.range n).mergeSort fun i j => d[i]! ≤ d[j]!)
  (order.map fun i => d[i]!, (List.range n).map fun r => order.map fun c => (v[r]!)[c]!)

def pyNumpyEigh {α : Type} [PyNumpyScalar α] (A : List (List α)) : List Float × List (List Float) :=
  let B := A.map (·.map toFloat)
  if pyNumpyIsSquare B then eighFloat B else PastaLean.pyPanic notSquareMsg
def pyNumpyEigvalsh {α : Type} [PyNumpyScalar α] (A : List (List α)) : List Float :=
  (pyNumpyEigh A).1
def pyScipyEigh {α : Type} [PyNumpyScalar α] (A : List (List α)) : List Float × List (List Float) :=
  let B := A.map (·.map toFloat)
  if pyNumpyIsSquare B then eighFloat B else PastaLean.pyPanic "ValueError: expected square matrix"
def pyScipyEigvalsh {α : Type} [PyNumpyScalar α] (A : List (List α)) : List Float :=
  (pyScipyEigh A).1

/-! ## Exact certificate on `ℚ` -/

/-- Decide whether `(w, V)` is an exact ascending orthonormal eigendecomposition of the
lower-triangle symmetric matrix of `A`. -/
def checkEigQ (A V : List (List ℚ)) (w : List ℚ) : Bool :=
  let n := A.length
  let M := lowerSymm (listToMat n A)
  let U := listToMat n V
  let d : Fin n → ℚ := fun i => w.getD i 0
  pyNumpyIsSquare A && w.length == n &&
    decide (M * U = U * diagonal d ∧ Uᵀ * U = 1 ∧ ∀ i j : Fin n, i ≤ j → d i ≤ d j)

section Theorems

theorem eighRWith_of_square (msg : String) (A : List (List ℝ)) (h : pyNumpyIsSquare A = true) :
    eighRWith msg A = (List.ofFn (eighW (eighInput A) (lowerSymm_hermitian _)),
      matToList (eighV (eighInput A) (lowerSymm_hermitian _))) := by
  unfold eighRWith
  rw [map_toReal_id]
  simp [eighReal, h]

/-- **List-level `numpy.linalg.eigh`.** For a square real input `a` with `w, v = eigh(a)`:
`a_sym @ v == v @ diag(w)`, `v.T @ v == I`, `v @ diag(w) @ v.T == a_sym` and `w` is sorted
ascending, where `a_sym` is the symmetric matrix read from `a`'s lower triangle (`a` itself if
symmetric). -/
theorem pyNumpyEighR_spec (A : List (List ℝ)) (h : pyNumpyIsSquare A = true) :
    let w := (pyNumpyEighR A).1
    let v := (pyNumpyEighR A).2
    let D := matToList (diagonal fun i : Fin A.length => w.getD i 0)
    pyNumpyMatmul (γ := ℝ) (matToList (eighInput A)) v = pyNumpyMatmul (γ := ℝ) v D ∧
    pyNumpyMatmul (γ := ℝ) (pyNumpyTranspose (γ := ℝ) v) v = matToList (1 : Matrix (Fin A.length) (Fin A.length) ℝ) ∧
    pyNumpyMatmul (γ := ℝ) (pyNumpyMatmul (γ := ℝ) v D) (pyNumpyTranspose (γ := ℝ) v) =
      matToList (eighInput A) ∧
    w.SortedLE := by
  intro w v D
  have hw : (fun i : Fin A.length => w.getD i 0) = eighW (eighInput A) (lowerSymm_hermitian _) := by
    funext i; simp [w, pyNumpyEighR, eighRWith_of_square _ A h, List.getD_eq_getElem?_getD]
  have hv : v = matToList (eighV (eighInput A) (lowerSymm_hermitian _)) := by
    simp [v, pyNumpyEighR, eighRWith_of_square _ A h]
  obtain ⟨e1, e2, -, e4, e5⟩ := eigh_spec (eighInput A) (lowerSymm_hermitian _)
  have hD : D = matToList (diagonal (eighW (eighInput A) (lowerSymm_hermitian _))) := by
    simp only [D, hw]
  rw [hv, hD]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [matmul_matToList_real, matmul_matToList_real, e4]
  · rw [transpose_matToList_real, matmul_matToList_real, e2]
  · rw [matmul_matToList_real, transpose_matToList_real, matmul_matToList_real, ← e1]
  · simp only [w, pyNumpyEighR, eighRWith_of_square _ A h]
    exact e5.sortedLE_ofFn

/-- For an already-symmetric input, `eighInput` is the input itself. -/
theorem eighInput_of_symm (A : List (List ℝ)) (h : pyNumpyIsSquare A = true)
    (hs : (listToMat A.length A)ᵀ = listToMat A.length A) :
    matToList (eighInput A) = A := by
  rw [eighInput, lowerSymm_eq _ hs, matToList_listToMat A (square_rows A h)]

/-- `eigvalsh` is `eigh`'s first component, and `scipy` agrees with `numpy`. -/
theorem pyNumpyEigvalshR_eq {α : Type} [PyNumpyRealScalar α] (A : List (List α)) :
    pyNumpyEigvalshR A = (pyNumpyEighR A).1 := rfl

theorem pyScipyEighR_eq {α : Type} [PyNumpyRealScalar α] (A : List (List α))
    (h : pyNumpyIsSquare (A.map (·.map PyNumpyRealScalar.toReal)) = true) :
    pyScipyEighR A = pyNumpyEighR A := by
  simp [pyScipyEighR, pyNumpyEighR, eighRWith, eighReal, h]

/-- The eigenvalues returned are the roots of the characteristic polynomial, sorted. -/
theorem pyNumpyEigvalshR_roots (A : List (List ℝ)) (h : pyNumpyIsSquare A = true) :
    ((pyNumpyEigvalshR A : List ℝ) : Multiset ℝ) = (eighInput A).charpoly.roots ∧
    (pyNumpyEigvalshR A).SortedLE := by
  simp only [pyNumpyEigvalshR, eighRWith_of_square _ A h]
  exact ⟨(eighW_roots _ _).symm, (eighW_monotone _ _).sortedLE_ofFn⟩

/-- The eigenvalues returned sum to the trace of the input (the diagonal is read as is). -/
theorem pyNumpyEigvalshR_sum (A : List (List ℝ)) (h : pyNumpyIsSquare A = true) :
    (pyNumpyEigvalshR A).sum = (listToMat A.length A).trace := by
  simp only [pyNumpyEigvalshR, eighRWith_of_square _ A h, List.sum_ofFn]
  exact (eighW_sum _ _).trans (by simp [Matrix.trace, eighInput, lowerSymm])

theorem listToMat_map {n : ℕ} (A : List (List ℚ)) :
    listToMat n (A.map (·.map (fun q : ℚ => (q : ℝ)))) = (listToMat n A).map (Rat.castHom ℝ) := by
  ext i j
  simp only [listToMat, of_apply, map_apply, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases h : A[(i : ℕ)]? <;> simp
  rename_i r
  cases r[(j : ℕ)]? <;> simp

theorem lowerSymm_map {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) :
    lowerSymm (M.map (Rat.castHom ℝ)) = (lowerSymm M).map (Rat.castHom ℝ) := by
  ext i j; simp only [lowerSymm, of_apply, map_apply]; split_ifs <;> rfl

theorem isSquare_map {α β : Type} (f : α → β) (A : List (List α)) :
    pyNumpyIsSquare (A.map (·.map f)) = pyNumpyIsSquare A := by
  cases A with
  | nil => rfl
  | cons r rs => simp [pyNumpyIsSquare, pyNumpyIsRectangular, List.all_map, Function.comp_def]

/-- **Soundness of the exact certificate.** If `checkEigQ A V w` passes, then
`eigvalsh(A)` (the provable twin over `ℝ`) is exactly `w`. -/
theorem checkEigQ_sound (A V : List (List ℚ)) (w : List ℚ) (hc : checkEigQ A V w = true) :
    pyNumpyEigvalshR A = w.map (fun q : ℚ => (q : ℝ)) := by
  simp only [checkEigQ, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  obtain ⟨⟨hsq, hlen⟩, hMU, hUU, hmono⟩ := hc
  set B : List (List ℝ) := A.map (·.map PyNumpyRealScalar.toReal) with hB
  have hBl : B.length = A.length := by simp [hB]
  have hsqB : pyNumpyIsSquare B = true := by rw [hB, isSquare_map]; exact hsq
  -- transport the ℚ identities to size `B.length` and to `ℝ`
  have key : ∀ (n : ℕ) (hn : n = A.length),
      (lowerSymm (listToMat n A)).map (Rat.castHom ℝ) =
        (listToMat n V).map (Rat.castHom ℝ) * diagonal (fun i : Fin n => ((w.getD i 0 : ℚ) : ℝ)) *
          ((listToMat n V).map (Rat.castHom ℝ))ᵀ ∧
      ((listToMat n V).map (Rat.castHom ℝ))ᵀ * (listToMat n V).map (Rat.castHom ℝ) = 1 ∧
      Monotone (fun i : Fin n => ((w.getD i 0 : ℚ) : ℝ)) := by
    intro n hn
    subst hn
    have h1 := congrArg (fun X => X.map (Rat.castHom ℝ)) hMU
    simp only [Matrix.map_mul, diagonal_map (map_zero _)] at h1
    have hd : (fun m : Fin A.length => (Rat.castHom ℝ) (w.getD m 0)) =
        fun i : Fin A.length => ((w.getD (i : ℕ) 0 : ℚ) : ℝ) := rfl
    rw [hd] at h1
    have h2 := congrArg (fun X => X.map (Rat.castHom ℝ)) hUU
    simp only [Matrix.map_mul, transpose_map, Matrix.map_one _ (map_zero _) (map_one _)] at h2
    refine ⟨?_, h2, fun i j hij => Rat.cast_le.mpr (hmono i j hij)⟩
    rw [← h1, Matrix.mul_assoc, orth_comm h2, Matrix.mul_one]
  obtain ⟨k1, k2, k3⟩ := key B.length hBl
  have hM : eighInput B = (lowerSymm (listToMat B.length A)).map (Rat.castHom ℝ) := by
    show lowerSymm (listToMat B.length (A.map (·.map (fun q : ℚ => (q : ℝ))))) = _
    rw [listToMat_map, lowerSymm_map]
  have hu := eigh_eigenvalues_unique (eighInput B) (lowerSymm_hermitian _) k2 k3 (hM.trans k1)
  have : pyNumpyEigvalshR A = List.ofFn (eighW (eighInput B) (lowerSymm_hermitian _)) := by
    show (eighReal notSquareMsg B).1 = _
    unfold eighReal
    simp only [hsqB, ite_true]
  rw [this, ← hu]
  apply List.ext_getElem (by simp [hBl, hlen])
  intro i h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp at h1; omega : i < w.length)]

end Theorems

end Libraries.numpy
