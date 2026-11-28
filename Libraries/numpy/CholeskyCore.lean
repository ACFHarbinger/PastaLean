import Mathlib
import Libraries.scipy.LUCore

/-!
# LDLᵀ and Cholesky (provable twin)

* `ldl A = (L, d)`: square-root-free, over any field (runs under `#eval` on `ℚ`).
  For symmetric `A` whose pivots `d i` are all nonzero, `A = L * diagonal d * Lᵀ`
  with `L` unit lower-triangular (`ldl_spec`).
* Over an ordered field with trivial star (`ℚ`, `ℝ`):
  `A.PosDef ↔ Aᵀ = A ∧ ∀ i, 0 < d i` (`ldl_posDef_iff`), so the pivot signs are an
  *exact* positive-definiteness test.
* `chol A = L * diagonal (√d)` over `ℝ`: for `A.PosDef`, `A = C * Cᵀ`, `C` lower-triangular
  with positive diagonal (`chol_spec`), and such a factor is unique (`cholesky_unique`).
-/

set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false

namespace Libraries.numpy.Cholesky

open Matrix Libraries.scipy.LU

variable {K : Type*} [Field K]

/-- Recursive LDLᵀ (no pivoting). Returns `(L, d)`. -/
def ldlAux : (n : ℕ) → Matrix (Fin n) (Fin n) K → Matrix (Fin n) (Fin n) K × (Fin n → K)
  | 0, _ => (1, 0)
  | n + 1, A =>
    let d := A 0 0
    let l : Fin n → K := fun i => A i.succ 0 * d⁻¹
    let S : Matrix (Fin n) (Fin n) K :=
      materialize (Matrix.of fun i j => A i.succ j.succ - l i * A 0 j.succ)
    let res := ldlAux n S
    (Matrix.of (vecCons (vecCons 1 0) fun i => vecCons (l i) (res.1 i)), vecCons d res.2)

/-- `ldl A = (L, d)`. -/
def ldl {n : ℕ} (A : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K × (Fin n → K) :=
  ldlAux n A

/-- The Schur complement used at each step. -/
def schur {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => A i.succ j.succ - A i.succ 0 * (A 0 0)⁻¹ * A 0 j.succ

theorem ldlAux_succ {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    ldlAux (n + 1) A =
      (Matrix.of (vecCons (vecCons 1 0) fun i =>
          vecCons (A i.succ 0 * (A 0 0)⁻¹) ((ldlAux n (schur A)).1 i)),
       vecCons (A 0 0) (ldlAux n (schur A)).2) := by
  have : materialize (Matrix.of fun i j => A i.succ j.succ - A i.succ 0 * (A 0 0)⁻¹ * A 0 j.succ)
      = schur A := by simp [schur]
  simp only [ldlAux, this]

theorem schur_symm {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (hA : Aᵀ = A) :
    (schur A)ᵀ = schur A := by
  have h : ∀ i j, A j i = A i j := fun i j => by rw [← transpose_apply A i j, hA]
  ext i j
  simp only [transpose_apply, schur, of_apply]
  rw [h j.succ i.succ, h 0 i.succ, h j.succ 0]
  ring

theorem ldl_L_diag : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) K) (i : Fin n), (ldlAux n A).1 i i = 1
  | 0, _, i => i.elim0
  | n + 1, A, i => by
    rw [ldlAux_succ]
    refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · simp [ldl_L_diag n (schur A) i]

theorem ldl_L_lower : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) K), (ldlAux n A).1.IsLowerTriangular
  | 0, _ => fun i => i.elim0
  | n + 1, A => by
    intro i j hij
    simp only [OrderDual.toDual_lt_toDual] at hij
    rw [ldlAux_succ]
    revert hij
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · intro _; simp
    · intro h; exact absurd h (Fin.not_lt_zero _)
    · intro h
      simp only [of_apply, cons_val_succ]
      exact ldl_L_lower n (schur A) (by simpa using h)

theorem ldt_apply {n : ℕ} (L : Matrix (Fin n) (Fin n) K) (d : Fin n → K) (i j : Fin n) :
    (L * diagonal d * Lᵀ) i j = ∑ k, L i k * d k * L j k := by
  simp [Matrix.mul_apply, diagonal, mul_assoc]

/-- **LDLᵀ identity.** Symmetric `A` with nonzero pivots: `A = L * diagonal d * Lᵀ`. -/
theorem ldl_spec : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) K), Aᵀ = A →
    (∀ i, (ldlAux n A).2 i ≠ 0) →
    A = (ldlAux n A).1 * diagonal (ldlAux n A).2 * ((ldlAux n A).1)ᵀ
  | 0, A, _, _ => by ext i; exact i.elim0
  | n + 1, A, hA, hd => by
    have h : ∀ i j, A j i = A i j := fun i j => by rw [← transpose_apply A i j, hA]
    rw [ldlAux_succ] at hd ⊢
    have hd0 : A 0 0 ≠ 0 := by simpa using hd 0
    have hd' : ∀ i, (ldlAux n (schur A)).2 i ≠ 0 := fun i => by simpa using hd i.succ
    have ih := ldl_spec n (schur A) (schur_symm A hA) hd'
    set L' := (ldlAux n (schur A)).1
    set d' := (ldlAux n (schur A)).2
    have ihij : ∀ i j, schur A i j = ∑ k, L' i k * d' k * L' j k := by
      intro i j
      conv_lhs => rw [ih]
      exact ldt_apply _ _ _ _
    refine Matrix.ext fun i j => ?_
    rw [ldt_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · simp [h 0 j.succ]; field_simp
    · simp; field_simp
    · have := ihij i j
      simp only [schur, of_apply] at this
      simp only [of_apply, cons_val_succ, cons_val_zero]
      rw [← this, h 0 j.succ]
      field_simp
      ring


/-! ## Triangular helpers -/

/-- A lower-triangular matrix with nonzero diagonal has an injective `mulVec` for its
transpose (it is invertible). -/
theorem transpose_mulVec_injective {n : ℕ} {L : Matrix (Fin n) (Fin n) K}
    (hL : L.IsLowerTriangular) (hd : ∀ i, L i i ≠ 0) : Function.Injective Lᵀ.mulVec := by
  rw [mulVec_injective_iff_isUnit, isUnit_transpose, isUnit_iff_isUnit_det,
    det_of_isLowerTriangular _ hL, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => hd i

theorem isUnit_det_of_lower {n : ℕ} {L : Matrix (Fin n) (Fin n) K}
    (hL : L.IsLowerTriangular) (hd : ∀ i, L i i ≠ 0) : IsUnit L.det := by
  rw [det_of_isLowerTriangular _ hL, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => hd i

/-! ## The elimination matrix -/

/-- The elimination matrix `F` with `F * A * Fᵀ = [[a, 0], [0, schur A]]`. -/
def elim {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of (vecCons (vecCons 1 0) fun i =>
    vecCons (-(A i.succ 0 * (A 0 0)⁻¹)) ((1 : Matrix (Fin n) (Fin n) K) i))

theorem elim_lower {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    (elim A).IsLowerTriangular := by
  intro i j hij
  simp only [OrderDual.toDual_lt_toDual] at hij
  revert hij
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · simp
  · intro _; simp [elim]
  · intro h; exact absurd h (Fin.not_lt_zero _)
  · intro h
    simp [elim, Matrix.one_apply, ne_of_lt (Fin.succ_lt_succ_iff.mp h)]

theorem elim_diag {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (i : Fin (n + 1)) :
    elim A i i = 1 := by
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [elim]

theorem triple_apply {n : ℕ} (F A : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    (F * A * Fᵀ) i j = ∑ k, ∑ m, F i k * A k m * F j m := by
  simp [Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_comm

theorem elim_schur {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (hA : Aᵀ = A)
    (hd : A 0 0 ≠ 0) :
    (elim A * A * (elim A)ᵀ).submatrix Fin.succ Fin.succ = schur A := by
  have h : ∀ i j, A j i = A i j := fun i j => by rw [← transpose_apply A i j, hA]
  ext i j
  simp only [submatrix_apply, triple_apply, Fin.sum_univ_succ]
  simp [elim, schur, Matrix.one_apply, h 0 j.succ, h 0 i.succ, Finset.sum_add_distrib,
    Finset.sum_neg_distrib]
  field_simp
  ring

/-! ## Positive definiteness -/

section Ordered

variable [LinearOrder K] [IsStrictOrderedRing K] [StarRing K] [TrivialStar K]
  [StarOrderedRing K]

theorem symm_of_posDef {n : ℕ} {A : Matrix (Fin n) (Fin n) K} (hA : A.PosDef) : Aᵀ = A := by
  have := hA.1
  rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this

/-- The Schur complement of a positive-definite matrix is positive definite. -/
theorem posDef_schur {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) K} (hA : A.PosDef) :
    (schur A).PosDef := by
  have hd : A 0 0 ≠ 0 := (hA.diag_pos (i := 0)).ne'
  rw [← elim_schur A (symm_of_posDef hA) hd]
  refine PosDef.submatrix ?_ (Fin.succ_injective _)
  have := hA.conjTranspose_mul_mul_same
    (transpose_mulVec_injective (elim_lower A) (fun i => by simp [elim_diag]))
  rwa [conjTranspose_eq_transpose_of_trivial, transpose_transpose] at this

/-- Positive definite ⇒ every LDLᵀ pivot is positive. -/
theorem ldl_pos_of_posDef : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) K), A.PosDef →
    ∀ i, 0 < (ldlAux n A).2 i
  | 0, _, _, i => i.elim0
  | n + 1, A, hA, i => by
    rw [ldlAux_succ]
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using hA.diag_pos (i := 0)
    · simpa using ldl_pos_of_posDef n (schur A) (posDef_schur hA) i

/-- **Exact PD test.** A matrix is positive definite iff it is symmetric and all its LDLᵀ
pivots are positive. -/
theorem ldl_posDef_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    A.PosDef ↔ Aᵀ = A ∧ ∀ i, 0 < (ldl A).2 i := by
  constructor
  · intro hA
    exact ⟨symm_of_posDef hA, ldl_pos_of_posDef n A hA⟩
  · rintro ⟨hs, hp⟩
    have he := ldl_spec n A hs (fun i => (hp i).ne')
    have hD : (diagonal (ldlAux n A).2).PosDef := posDef_diagonal_iff.mpr hp
    have := hD.conjTranspose_mul_mul_same
      (transpose_mulVec_injective (ldl_L_lower n A) (fun i => by simp [ldl_L_diag]))
    rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose, ← he] at this
    exact this

end Ordered

/-! ## Uniqueness of the Cholesky factor -/

section Unique

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- `L Lᵀ = M Mᵀ` with `L`, `M` lower-triangular with positive diagonal ⇒ `L = M`. -/
theorem cholesky_unique {n : ℕ} {L M : Matrix (Fin n) (Fin n) K}
    (hL : L.IsLowerTriangular) (hM : M.IsLowerTriangular)
    (hLd : ∀ i, 0 < L i i) (hMd : ∀ i, 0 < M i i) (h : L * Lᵀ = M * Mᵀ) : L = M := by
  have uL := isUnit_det_of_lower hL (fun i => (hLd i).ne')
  have uM := isUnit_det_of_lower hM (fun i => (hMd i).ne')
  letI := M.invertibleOfIsUnitDet uM
  letI := L.invertibleOfIsUnitDet uL
  -- X := M⁻¹ L is lower; it also equals Mᵀ (Lᵀ)⁻¹ = (L⁻¹ M)ᵀ, which is upper
  set X := M⁻¹ * L with hX
  have hXl : X.IsLowerTriangular :=
    (blockTriangular_inv_of_blockTriangular hM).mul hL
  have hXu : X = (L⁻¹ * M)ᵀ := by
    rw [transpose_mul, transpose_nonsing_inv, hX]
    have hLT : IsUnit Lᵀ.det := by rwa [det_transpose]
    calc M⁻¹ * L = M⁻¹ * L * (Lᵀ * Lᵀ⁻¹) := by rw [mul_nonsing_inv _ hLT, Matrix.mul_one]
      _ = M⁻¹ * (L * Lᵀ) * Lᵀ⁻¹ := by simp only [Matrix.mul_assoc]
      _ = M⁻¹ * (M * Mᵀ) * Lᵀ⁻¹ := by rw [h]
      _ = Mᵀ * Lᵀ⁻¹ := by rw [← Matrix.mul_assoc M⁻¹, inv_mul_of_invertible, Matrix.one_mul]
  have hYl : (L⁻¹ * M).IsLowerTriangular :=
    (blockTriangular_inv_of_blockTriangular hL).mul hM
  -- off-diagonal entries of X vanish
  have hoff : ∀ i j, i ≠ j → X i j = 0 := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact hXl (by simpa using hlt)
    · rw [hXu, transpose_apply]; exact hYl (by simpa using hlt)
  have hdiag : X = diagonal fun i => X i i := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [diagonal_apply_ne _ hij, hoff i j hij]
  -- L = M X, so L i i = M i i * X i i and X i i > 0
  have hLMX : L = M * X := by rw [hX, mul_inv_cancel_left_of_invertible]
  have hpos : ∀ i, 0 < X i i := by
    intro i
    have e : L i i = M i i * X i i := by
      rw [hLMX, hdiag, mul_diagonal]
      simp
    have := hLd i
    rw [e] at this
    exact pos_of_mul_pos_right this (hMd i).le
  -- X Xᵀ = 1 (since X = (L⁻¹ M)ᵀ and X (L⁻¹ M) = 1), so X i i ^ 2 = 1
  have hXX : X * Xᵀ = 1 := by
    have hT : Xᵀ = L⁻¹ * M := by rw [hXu, transpose_transpose]
    rw [hT, hX, Matrix.mul_assoc, mul_inv_cancel_left_of_invertible, inv_mul_of_invertible]
  have hone : X = 1 := by
    rw [hdiag]
    ext i j
    have e := congrFun (congrFun hXX i) i
    rw [hdiag, diagonal_transpose, diagonal_mul_diagonal, diagonal_apply_eq,
      Matrix.one_apply_eq] at e
    have hi : X i i = 1 := by
      have hp := hpos i
      nlinarith [sq_nonneg (X i i - 1)]
    by_cases hij : i = j
    · subst hij; simp [hi]
    · simp [diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  rw [hLMX, hone, Matrix.mul_one]

end Unique

/-! ## Cholesky over `ℝ` -/

/-- `chol A = L * diagonal (√d)`. -/
noncomputable def chol {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (ldl A).1 * diagonal fun i => √((ldl A).2 i)

theorem chol_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    chol A i j = (ldl A).1 i j * √((ldl A).2 j) := by
  simp [chol, mul_diagonal]

theorem chol_lower {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : (chol A).IsLowerTriangular := by
  intro i j hij
  rw [chol_apply]
  simp [ldl, ldl_L_lower n A hij]

theorem chol_diag {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    chol A i i = √((ldl A).2 i) := by
  rw [chol_apply, ldl, ldl_L_diag, one_mul]

/-- **Cholesky.** For positive-definite `A`: `A = C * Cᵀ`, `C` lower-triangular with
positive diagonal. -/
theorem chol_spec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) :
    A = chol A * (chol A)ᵀ ∧ (chol A).IsLowerTriangular ∧ ∀ i, 0 < chol A i i := by
  have hp := ldl_pos_of_posDef n A hA
  refine ⟨?_, chol_lower A, fun i => by rw [chol_diag]; exact Real.sqrt_pos.mpr (hp i)⟩
  have he := ldl_spec n A (symm_of_posDef hA) (fun i => (hp i).ne')
  rw [chol, transpose_mul, diagonal_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _),
    diagonal_mul_diagonal]
  have : (fun i => √((ldl A).2 i) * √((ldl A).2 i)) = (ldl A).2 := by
    funext i; exact Real.mul_self_sqrt (hp i).le
  rw [this, ← Matrix.mul_assoc]
  exact he

/-- The Cholesky factor of a PD matrix is the unique lower-triangular, positive-diagonal `C`
with `A = C Cᵀ`. -/
theorem chol_unique {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef)
    (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.IsLowerTriangular) (hCd : ∀ i, 0 < C i i)
    (hAC : A = C * Cᵀ) : C = chol A := by
  obtain ⟨h1, h2, h3⟩ := chol_spec A hA
  exact cholesky_unique hC h2 hCd h3 (hAC ▸ h1)

end Libraries.numpy.Cholesky
