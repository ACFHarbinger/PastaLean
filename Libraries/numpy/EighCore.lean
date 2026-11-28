import Mathlib
import Libraries.numpy.CholeskyCore

/-!
# Symmetric eigendecomposition `eigh` (provable twin)

For a symmetric real matrix `A : Matrix (Fin k) (Fin k) ℝ` (`hA : A.IsHermitian`):

* `eighW A hA : Fin k → ℝ`, the eigenvalues in **ascending** order (numpy's order), and
  `eighV A hA`, an orthogonal matrix of eigenvectors (columns). They are built from Mathlib's
  `IsHermitian.eigenvalues` / `eigenvectorUnitary` and then sorted with `Tuple.sort`.
* `eigh_spec`: `A = V diag(w) Vᵀ`, `VᵀV = VVᵀ = 1`, `A V = V diag(w)`, and `w` is monotone.
* `sort_preserves`: permuting columns and eigenvalues together keeps `V diag(w) Vᵀ` unchanged.
* `eigh_eigenvalues_unique`: any orthogonal `U` and monotone `μ` with `A = U diag(μ) Uᵀ`
  give `μ = eighW`. `eighW_charpoly` / `eighW_roots`: they are the roots of the
  characteristic polynomial.
* Eigenvector uniqueness, stated honestly:
  * `funcCalc_unique`: `V diag(f ∘ w) Vᵀ` does not depend on the choice of `V`, for every `f`.
    The spectral projections (`eigenProj_unique`) are a special case.
  * `eigvec_unique_of_strictMono`: for distinct eigenvalues, each column is determined up to
    sign.
* `posDef_iff_eighW_pos`, `eighW_pos_iff_ldl_pos`: link to `PosDef` and to the LDLᵀ pivots.
* `rayleigh_min`, `dlt_min`: Rayleigh quotient bound, and the DLT payoff. The eigenvector for
  the smallest eigenvalue of `BᵀB` minimises `‖B h‖` over unit `h`.
-/

set_option linter.unusedSectionVars false

namespace Libraries.numpy.Eigh

open Matrix

variable {k : ℕ}

/-! ## Orthogonal matrices -/

theorem orth_comm {U : Matrix (Fin k) (Fin k) ℝ} (h : Uᵀ * U = 1) : U * Uᵀ = 1 :=
  mul_eq_one_comm.mp h

/-- Permuting columns and eigenvalues together does not change `V diag(w) Vᵀ`. -/
theorem sort_preserves (V : Matrix (Fin k) (Fin k) ℝ) (w : Fin k → ℝ) (σ : Equiv.Perm (Fin k)) :
    V.submatrix id σ * diagonal (w ∘ σ) * (V.submatrix id σ)ᵀ = V * diagonal w * Vᵀ := by
  have h1 : V.submatrix id σ * diagonal (w ∘ σ) = (V * diagonal w).submatrix id σ := by
    ext i j; simp [mul_diagonal]
  rw [h1, transpose_submatrix, submatrix_mul_equiv, submatrix_id_id]

theorem submatrix_orth {V : Matrix (Fin k) (Fin k) ℝ} (h : Vᵀ * V = 1) (σ : Equiv.Perm (Fin k)) :
    (V.submatrix id σ)ᵀ * V.submatrix id σ = 1 := by
  ext i j
  have := congrFun (congrFun h (σ i)) (σ j)
  simpa [Matrix.mul_apply, Matrix.one_apply] using this

/-! ## Mathlib's decomposition, then sorted -/

/-- Mathlib's eigenvector matrix (column `j` is `eigenvectorBasis j`). -/
noncomputable def V0 (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.IsHermitian) :
    Matrix (Fin k) (Fin k) ℝ := (hA.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ)

theorem V0_orth (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.IsHermitian) : (V0 A hA)ᵀ * V0 A hA = 1 := by
  have := UnitaryGroup.star_mul_self hA.eigenvectorUnitary
  rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this

theorem V0_eig (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.IsHermitian) :
    A * V0 A hA = V0 A hA * diagonal hA.eigenvalues := by
  ext i j
  have := congrFun (hA.mulVec_eigenvectorBasis j) i
  rw [mul_diagonal, Matrix.mul_apply]
  simp only [V0, IsHermitian.eigenvectorUnitary_apply]
  simpa [mulVec, dotProduct, mul_comm] using this

/-- The sorting permutation. -/
noncomputable def perm (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.IsHermitian) : Equiv.Perm (Fin k) :=
  Tuple.sort hA.eigenvalues

/-- Eigenvalues in ascending order (numpy's `w`). -/
noncomputable def eighW (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.IsHermitian) : Fin k → ℝ :=
  hA.eigenvalues ∘ perm A hA

/-- Orthonormal eigenvectors as columns, in the order of `eighW` (numpy's `v`). -/
noncomputable def eighV (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.IsHermitian) :
    Matrix (Fin k) (Fin k) ℝ := (V0 A hA).submatrix id (perm A hA)

theorem eighW_monotone (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.IsHermitian) :
    Monotone (eighW A hA) := Tuple.monotone_sort _

theorem eighV_orth (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.IsHermitian) :
    (eighV A hA)ᵀ * eighV A hA = 1 := submatrix_orth (V0_orth A hA) _

theorem eighV_orth' (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.IsHermitian) :
    eighV A hA * (eighV A hA)ᵀ = 1 := orth_comm (eighV_orth A hA)

theorem eighV_eig (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.IsHermitian) :
    A * eighV A hA = eighV A hA * diagonal (eighW A hA) := by
  have h := V0_eig A hA
  ext i j
  have := congrFun (congrFun h i) (perm A hA j)
  rw [mul_diagonal] at this
  rw [mul_diagonal]
  simp only [eighV, eighW, Matrix.mul_apply, submatrix_apply, id, Function.comp] at this ⊢
  exact this

/-- **Spectral theorem, numpy form.** -/
theorem eigh_spec (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.IsHermitian) :
    A = eighV A hA * diagonal (eighW A hA) * (eighV A hA)ᵀ ∧
    (eighV A hA)ᵀ * eighV A hA = 1 ∧ eighV A hA * (eighV A hA)ᵀ = 1 ∧
    A * eighV A hA = eighV A hA * diagonal (eighW A hA) ∧ Monotone (eighW A hA) := by
  refine ⟨?_, eighV_orth A hA, eighV_orth' A hA, eighV_eig A hA, eighW_monotone A hA⟩
  rw [← eighV_eig, Matrix.mul_assoc, eighV_orth', Matrix.mul_one]


/-- **Trace = sum of eigenvalues.** -/
theorem eighW_sum (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.IsHermitian) :
    ∑ i, eighW A hA i = A.trace := by
  obtain ⟨e1, e2, -, -, -⟩ := eigh_spec A hA
  conv_rhs => rw [e1]
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, e2, Matrix.one_mul, trace_diagonal]

/-- **Eigenpair equations**: `A vⱼ = wⱼ vⱼ` for column `j`, and the columns are orthonormal. -/
theorem eigh_eigenpair (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.IsHermitian) (j : Fin k) :
    A *ᵥ (fun i => eighV A hA i j) = eighW A hA j • (fun i => eighV A hA i j) := by
  ext i
  have := congrFun (congrFun (eighV_eig A hA) i) j
  rw [mul_diagonal] at this
  simpa [Matrix.mul_apply, mulVec, dotProduct, mul_comm] using this

theorem eigh_orthonormal (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.IsHermitian) (i j : Fin k) :
    (fun l => eighV A hA l i) ⬝ᵥ (fun l => eighV A hA l j) = if i = j then 1 else 0 := by
  have := congrFun (congrFun (eighV_orth A hA) i) j
  simpa [Matrix.mul_apply, dotProduct, Matrix.one_apply] using this

/-! ## Eigenvalues are unique (characteristic polynomial) -/

open Polynomial in
theorem charpoly_of_decomp {U : Matrix (Fin k) (Fin k) ℝ} {μ : Fin k → ℝ} (hU : Uᵀ * U = 1)
    {A : Matrix (Fin k) (Fin k) ℝ} (h : A = U * diagonal μ * Uᵀ) :
    A.charpoly = ∏ i, (X - C (μ i)) := by
  rw [h, Matrix.mul_assoc, charpoly_mul_comm, Matrix.mul_assoc, hU, Matrix.mul_one,
    charpoly_diagonal]

open Polynomial in
theorem roots_of_decomp {U : Matrix (Fin k) (Fin k) ℝ} {μ : Fin k → ℝ} (hU : Uᵀ * U = 1)
    {A : Matrix (Fin k) (Fin k) ℝ} (h : A = U * diagonal μ * Uᵀ) :
    A.charpoly.roots = ↑(List.ofFn μ) := by
  rw [charpoly_of_decomp hU h, roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun i _ => X_sub_C_ne_zero _)]
  simp [roots_X_sub_C, ← Fin.univ_val_map]

open Polynomial in
/-- `eighW` lists the roots of the characteristic polynomial (with multiplicity). -/
theorem eighW_charpoly (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.IsHermitian) :
    A.charpoly = ∏ i, (X - C (eighW A hA i)) :=
  charpoly_of_decomp (eighV_orth A hA) (eigh_spec A hA).1

theorem eighW_roots (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.IsHermitian) :
    A.charpoly.roots = ↑(List.ofFn (eighW A hA)) :=
  roots_of_decomp (eighV_orth A hA) (eigh_spec A hA).1

/-- **Uniqueness of the sorted eigenvalues.** -/
theorem eigh_eigenvalues_unique (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.IsHermitian)
    {U : Matrix (Fin k) (Fin k) ℝ} {μ : Fin k → ℝ} (hU : Uᵀ * U = 1) (hμ : Monotone μ)
    (h : A = U * diagonal μ * Uᵀ) : μ = eighW A hA := by
  have e := (roots_of_decomp hU h).symm.trans (eighW_roots A hA)
  rw [Multiset.coe_eq_coe] at e
  exact List.ofFn_injective (e.eq_of_sortedLE hμ.sortedLE_ofFn (eighW_monotone A hA).sortedLE_ofFn)


/-! ## Eigenvectors: honest uniqueness -/

/-- Two orthogonal diagonalisations with the same eigenvalues: `M = UᵀV` commutes with
`diag(w)`, so `M i j ≠ 0` only when `w i = w j`. -/
theorem change_of_basis_block {U V : Matrix (Fin k) (Fin k) ℝ} {w : Fin k → ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (h : U * diagonal w * Uᵀ = V * diagonal w * Vᵀ) (i j : Fin k) (hij : (Uᵀ * V) i j ≠ 0) :
    w i = w j := by
  have e1 : Uᵀ * (U * diagonal w * Uᵀ) * V = diagonal w * (Uᵀ * V) := by
    simp only [← Matrix.mul_assoc, hU, Matrix.one_mul]
  have e2 : Uᵀ * (V * diagonal w * Vᵀ) * V = Uᵀ * V * diagonal w := by
    simp only [Matrix.mul_assoc, hV, Matrix.mul_one]
  rw [h, e2] at e1
  have := congrFun (congrFun e1 i) j
  rw [mul_diagonal, diagonal_mul] at this
  have : (Uᵀ * V) i j * (w j - w i) = 0 := by rw [mul_sub]; linarith
  rcases mul_eq_zero.mp this with h0 | h0
  · exact absurd h0 hij
  · linarith

/-- **Functional calculus is basis-independent.** If `A = U diag(w) Uᵀ = V diag(w) Vᵀ` with `U`,
`V` orthogonal, then `U diag(f ∘ w) Uᵀ = V diag(f ∘ w) Vᵀ` for every `f : ℝ → ℝ`. Taking `f` to be
the indicator of `{λ}` shows the eigenspace projections are unique, even when `V` itself is not. -/
theorem funcCalc_unique {U V : Matrix (Fin k) (Fin k) ℝ} {w : Fin k → ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (h : U * diagonal w * Uᵀ = V * diagonal w * Vᵀ) (f : ℝ → ℝ) :
    U * diagonal (f ∘ w) * Uᵀ = V * diagonal (f ∘ w) * Vᵀ := by
  set M := Uᵀ * V with hM
  have hcomm : diagonal (f ∘ w) * M = M * diagonal (f ∘ w) := by
    ext i j
    rw [mul_diagonal, diagonal_mul]
    by_cases h0 : M i j = 0
    · simp [h0]
    · simp only [Function.comp, change_of_basis_block hU hV h i j h0]; ring
  have hVU : V = U * M := by rw [hM, ← Matrix.mul_assoc, orth_comm hU, Matrix.one_mul]
  have hMM : M * Mᵀ = 1 := by
    rw [hM, transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc V,
      orth_comm hV, Matrix.one_mul, hU]
  rw [hVU, transpose_mul, Matrix.mul_assoc U M, ← hcomm]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc M, hMM, Matrix.one_mul]

/-- **Distinct eigenvalues**: the eigenvector columns are unique up to sign. -/
theorem eigvec_unique_of_injective {U V : Matrix (Fin k) (Fin k) ℝ} {w : Fin k → ℝ}
    (hw : Function.Injective w) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (h : U * diagonal w * Uᵀ = V * diagonal w * Vᵀ) (j : Fin k) :
    ((fun i => V i j) = fun i => U i j) ∨ ((fun i => V i j) = fun i => -U i j) := by
  set M := Uᵀ * V with hM
  have hoff : ∀ i, i ≠ j → M i j = 0 := fun i hij => by
    by_contra h0; exact hij (hw (change_of_basis_block hU hV h i j h0))
  have hVU : V = U * M := by rw [hM, ← Matrix.mul_assoc, orth_comm hU, Matrix.one_mul]
  have hcol : ∀ l, V l j = U l j * M j j := by
    intro l
    rw [hVU, Matrix.mul_apply, Finset.sum_eq_single j]
    · intro i _ hij; rw [hoff i hij, mul_zero]
    · simp
  have hMtM : Mᵀ * M = 1 := by
    rw [hM, transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc U,
      orth_comm hU, Matrix.one_mul, hV]
  have hsq : M j j * M j j = 1 := by
    have := congrFun (congrFun hMtM j) j
    rw [Matrix.mul_apply, Finset.sum_eq_single j] at this
    · simpa using this
    · intro i _ hij; simp [hoff i hij]
    · simp
  have : M j j = 1 ∨ M j j = -1 := by
    have : (M j j - 1) * (M j j + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · left; linarith
    · right; linarith
  rcases this with h1 | h1
  · left; funext l; rw [hcol, h1, mul_one]
  · right; funext l; rw [hcol, h1, mul_neg_one]

/-- Spectral projection onto the `λ`-eigenspace, built from `eighV`. -/
noncomputable def eigenProj (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.IsHermitian) (lam : ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  eighV A hA * diagonal (fun i => if eighW A hA i = lam then 1 else 0) * (eighV A hA)ᵀ

/-- **Eigenvector uniqueness for `eigh`.** Any orthogonal `U` and monotone `μ` with
`A = U diag(μ) Uᵀ` have `μ = eighW`, and give the same spectral projections and the same
`f(A)` for every `f`. -/
theorem eigh_unique (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.IsHermitian)
    {U : Matrix (Fin k) (Fin k) ℝ} {μ : Fin k → ℝ} (hU : Uᵀ * U = 1) (hμ : Monotone μ)
    (h : A = U * diagonal μ * Uᵀ) :
    μ = eighW A hA ∧
    (∀ f : ℝ → ℝ, U * diagonal (f ∘ μ) * Uᵀ = eighV A hA * diagonal (f ∘ eighW A hA) * (eighV A hA)ᵀ) ∧
    ∀ lam, U * diagonal (fun i => if μ i = lam then 1 else 0) * Uᵀ = eigenProj A hA lam := by
  have hμw := eigh_eigenvalues_unique A hA hU hμ h
  subst hμw
  have hd : U * diagonal (eighW A hA) * Uᵀ = eighV A hA * diagonal (eighW A hA) * (eighV A hA)ᵀ :=
    h.symm.trans (eigh_spec A hA).1
  refine ⟨rfl, fun f => funcCalc_unique hU (eighV_orth A hA) hd f, fun lam => ?_⟩
  exact funcCalc_unique hU (eighV_orth A hA) hd (fun x => if x = lam then 1 else 0)

/-- With distinct eigenvalues, `eigh`'s eigenvectors are unique up to the sign of each column. -/
theorem eigvec_unique_of_strictMono (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.IsHermitian)
    (hs : StrictMono (eighW A hA)) {U : Matrix (Fin k) (Fin k) ℝ} {μ : Fin k → ℝ}
    (hU : Uᵀ * U = 1) (hμ : Monotone μ) (h : A = U * diagonal μ * Uᵀ) (j : Fin k) :
    ((fun i => U i j) = fun i => eighV A hA i j) ∨ ((fun i => U i j) = fun i => -eighV A hA i j) := by
  have hμw := eigh_eigenvalues_unique A hA hU hμ h
  subst hμw
  exact eigvec_unique_of_injective hs.injective (eighV_orth A hA) hU
    ((eigh_spec A hA).1.symm.trans h) j

/-! ## Positive definiteness -/

theorem symm_of_hermitian {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsHermitian) : Aᵀ = A := by
  have := hA.eq
  rwa [conjTranspose_eq_transpose_of_trivial] at this

/-- `A` is positive definite iff all its eigenvalues are positive. -/
theorem posDef_iff_eighW_pos (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.IsHermitian) :
    A.PosDef ↔ ∀ i, 0 < eighW A hA i := by
  rw [hA.posDef_iff_eigenvalues_pos]
  constructor
  · intro h i; exact h _
  · intro h i; simpa [eighW] using h ((perm A hA).symm i)

/-- **Eigenvalues vs LDLᵀ pivots**: all eigenvalues are positive iff all LDLᵀ pivots are. -/
theorem eighW_pos_iff_ldl_pos (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.IsHermitian) :
    (∀ i, 0 < eighW A hA i) ↔ ∀ i, 0 < (Libraries.numpy.Cholesky.ldl A).2 i := by
  rw [← posDef_iff_eighW_pos, Libraries.numpy.Cholesky.ldl_posDef_iff]
  simp [symm_of_hermitian hA]

/-! ## Rayleigh quotient and the DLT minimiser -/

theorem quad_eq (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.IsHermitian) (x : Fin k → ℝ) :
    x ⬝ᵥ (A *ᵥ x) = ∑ i, eighW A hA i * ((eighV A hA)ᵀ *ᵥ x) i ^ 2 ∧
    x ⬝ᵥ x = ∑ i, ((eighV A hA)ᵀ *ᵥ x) i ^ 2 := by
  obtain ⟨h1, -, h3, -, -⟩ := eigh_spec A hA
  set V := eighV A hA
  set y := Vᵀ *ᵥ x with hy
  have hx : x = V *ᵥ y := by rw [hy, mulVec_mulVec, h3, one_mulVec]
  have key : ∀ z, x ⬝ᵥ (V *ᵥ z) = y ⬝ᵥ z := by
    intro z; rw [dotProduct_mulVec, ← mulVec_transpose]
  constructor
  · conv_lhs => rw [h1, ← mulVec_mulVec, ← mulVec_mulVec, key]
    simp [dotProduct, mulVec_diagonal, sq]; apply Finset.sum_congr rfl; intro i _; ring
  · conv_lhs => arg 2; rw [hx]
    rw [key]
    simp [dotProduct, sq]


/-- **Rayleigh bound**: `w₀ ‖x‖² ≤ xᵀ A x` for every `x` (`w₀` = smallest eigenvalue). -/
theorem rayleigh_lower {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (hA : A.IsHermitian)
    (x : Fin (k + 1) → ℝ) : eighW A hA 0 * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) := by
  obtain ⟨e1, e2⟩ := quad_eq A hA x
  rw [e1, e2, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_right (eighW_monotone A hA (Fin.zero_le i)) (sq_nonneg _)

/-- The first `eigh` eigenvector (smallest eigenvalue). -/
noncomputable def minEigvec {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (hA : A.IsHermitian) :
    Fin (k + 1) → ℝ := fun i => eighV A hA i 0

/-- **Rayleigh minimum**: over unit vectors, `xᵀ A x` is minimised by `v₀ = eigh(A)[1][:, 0]`, and
the minimum is `w₀`. -/
theorem rayleigh_min {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (hA : A.IsHermitian) :
    minEigvec A hA ⬝ᵥ minEigvec A hA = 1 ∧
    minEigvec A hA ⬝ᵥ (A *ᵥ minEigvec A hA) = eighW A hA 0 ∧
    ∀ x, x ⬝ᵥ x = 1 → minEigvec A hA ⬝ᵥ (A *ᵥ minEigvec A hA) ≤ x ⬝ᵥ (A *ᵥ x) := by
  have hn : minEigvec A hA ⬝ᵥ minEigvec A hA = 1 := by
    have := eigh_orthonormal A hA 0 0
    simp only [ite_true] at this
    exact this
  have hv : minEigvec A hA ⬝ᵥ (A *ᵥ minEigvec A hA) = eighW A hA 0 := by
    show (fun i => eighV A hA i 0) ⬝ᵥ (A *ᵥ fun i => eighV A hA i 0) = _
    rw [eigh_eigenpair, dotProduct_smul, smul_eq_mul]
    have := eigh_orthonormal A hA 0 0
    simp only [ite_true] at this
    rw [this, mul_one]
  refine ⟨hn, hv, fun x hx => ?_⟩
  rw [hv]
  simpa [hx] using rayleigh_lower A hA x

theorem gram_isHermitian {m k : ℕ} (B : Matrix (Fin m) (Fin k) ℝ) : (Bᵀ * B).IsHermitian := by
  have := isHermitian_conjTranspose_mul_self B
  rwa [conjTranspose_eq_transpose_of_trivial] at this

theorem norm_sq_mulVec {m k : ℕ} (B : Matrix (Fin m) (Fin k) ℝ) (h : Fin k → ℝ) :
    (B *ᵥ h) ⬝ᵥ (B *ᵥ h) = h ⬝ᵥ ((Bᵀ * B) *ᵥ h) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, dotProduct_comm]

/-- **DLT / homogeneous least squares.** For `B` (`m × (k+1)`), the eigenvector of `BᵀB` for its
smallest eigenvalue (`eigh(B.T @ B)[1][:, 0]`) is a unit vector minimising `‖B h‖²` over all unit `h`.
The minimum value is that eigenvalue. This is the step that estimates a homography `h` from
point correspondences. -/
theorem dlt_min {m k : ℕ} (B : Matrix (Fin m) (Fin (k + 1)) ℝ) :
    let v := minEigvec (Bᵀ * B) (gram_isHermitian B)
    v ⬝ᵥ v = 1 ∧ (B *ᵥ v) ⬝ᵥ (B *ᵥ v) = eighW (Bᵀ * B) (gram_isHermitian B) 0 ∧
    ∀ h, h ⬝ᵥ h = 1 → (B *ᵥ v) ⬝ᵥ (B *ᵥ v) ≤ (B *ᵥ h) ⬝ᵥ (B *ᵥ h) := by
  intro v
  obtain ⟨h1, h2, h3⟩ := rayleigh_min (Bᵀ * B) (gram_isHermitian B)
  refine ⟨h1, by rw [norm_sq_mulVec]; exact h2, fun h hh => ?_⟩
  rw [norm_sq_mulVec, norm_sq_mulVec]
  exact h3 h hh

end Libraries.numpy.Eigh
