import Mathlib

/-!
# LU decomposition with partial pivoting (provable twin)

For a square matrix `A : Matrix (Fin n) (Fin n) K` over a field `K` we compute
`σ : Perm (Fin n)`, `L`, `U` with

* `σ.permMatrix K * A = L * U`   (row-permuted `A` factors as `L * U`),
* `L` unit lower-triangular, `U` upper-triangular,
* `det A = sign σ * ∏ i, U i i`.

The algorithm is the textbook recursive one: pick a pivot row `p` in column 0,
swap it to the top, eliminate column 0 with multipliers `l i = A' (i+1) 0 / a`,
recurse on the Schur complement `S = B - l rᵀ`, and glue the pieces back.

The pivot is chosen by a `PivotRule`. The only thing the proofs need from it is:
"if the chosen entry is zero then the whole column is zero". Both
`PivotRule.firstNonzero` (any field with decidable equality) and
`PivotRule.partialPivot` (largest `|a i 0|`, what LAPACK/scipy do) satisfy it.
-/

namespace Libraries.scipy.LU

open Matrix Equiv

/-- How to choose the pivot row from the current first column `v`. -/
structure PivotRule (K : Type*) [Zero K] where
  choose : {n : ℕ} → (Fin (n + 1) → K) → Fin (n + 1)
  /-- If the chosen pivot is zero, the whole column is zero. -/
  spec : ∀ {n : ℕ} (v : Fin (n + 1) → K), v (choose v) = 0 → ∀ i, v i = 0

section Rules

/-- First nonzero entry of the column (falls back to row 0). Works over any field
with decidable equality, e.g. `ℚ`, `ZMod p`. -/
def PivotRule.firstNonzero (K : Type*) [Zero K] [DecidableEq K] : PivotRule K where
  choose v := ((List.finRange _).find? (fun i => decide (v i ≠ 0))).getD 0
  spec := by
    intro n v h i
    cases hf : (List.finRange (n + 1)).find? (fun i => decide (v i ≠ 0)) with
    | none =>
      have := List.find?_eq_none.mp hf i (List.mem_finRange i)
      simpa using this
    | some k =>
      have hk := List.find?_some hf
      rw [hf] at h
      simp only [Option.getD_some] at h
      simp [h] at hk

/-- Index of the first entry of largest absolute value (`argmax |v i|`, ties to the
smallest index, as LAPACK's `i?amax`). -/
def argmaxAbs {K : Type*} [Field K] [LinearOrder K] {n : ℕ} (v : Fin (n + 1) → K) :
    Fin (n + 1) :=
  (List.finRange (n + 1)).foldl (fun best i => if |v best| < |v i| then i else best) 0

theorem argmaxAbs_go {K : Type*} [Field K] [LinearOrder K] {n : ℕ} (v : Fin (n + 1) → K)
    (xs : List (Fin (n + 1))) (best : Fin (n + 1)) :
    |v best| ≤ |v (xs.foldl (fun best i => if |v best| < |v i| then i else best) best)| ∧
    ∀ i ∈ xs, |v i| ≤ |v (xs.foldl (fun best i => if |v best| < |v i| then i else best) best)| := by
  induction xs generalizing best with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    split_ifs with h
    · obtain ⟨h1, h2⟩ := ih x
      exact ⟨le_trans h.le h1, h1, h2⟩
    · obtain ⟨h1, h2⟩ := ih best
      exact ⟨h1, le_trans (not_lt.mp h) h1, h2⟩

theorem le_abs_argmaxAbs {K : Type*} [Field K] [LinearOrder K] {n : ℕ} (v : Fin (n + 1) → K)
    (i : Fin (n + 1)) : |v i| ≤ |v (argmaxAbs v)| :=
  (argmaxAbs_go v _ 0).2 i (List.mem_finRange i)

/-- Partial pivoting: the entry of largest absolute value. -/
def PivotRule.partialPivot (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    PivotRule K where
  choose v := argmaxAbs v
  spec := by
    intro n v h i
    have := le_abs_argmaxAbs v i
    rw [h, abs_zero] at this
    exact abs_nonpos_iff.mp this

end Rules

variable {K : Type*} [Field K]

omit [Field K] in
/-- Store a matrix's entries in a `Vector` table. Mathematically the identity
(`materialize_eq`); computationally it stops the closures from nesting, so `#eval`
is polynomial instead of exponential in `n`. -/
def materialize {m : ℕ} (M : Matrix (Fin m) (Fin m) K) : Matrix (Fin m) (Fin m) K :=
  let t := Vector.ofFn fun i => Vector.ofFn fun j => M i j
  Matrix.of fun i j => (t.get i).get j

omit [Field K] in
@[simp] theorem materialize_eq {m : ℕ} (M : Matrix (Fin m) (Fin m) K) : materialize M = M := by
  ext i j; simp [materialize]

/-- The recursive LU step. Returns `(σ, L, U)`. -/
def luAux (rule : PivotRule K) :
    (n : ℕ) → Matrix (Fin n) (Fin n) K →
      Perm (Fin n) × Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K
  | 0, _ => (1, 1, 1)
  | n + 1, A =>
    let p := rule.choose (fun i => A i 0)
    let A' := A.submatrix (swap 0 p) id
    let a := A' 0 0
    let r : Fin n → K := fun j => A' 0 j.succ
    let l : Fin n → K := fun i => A' i.succ 0 * a⁻¹
    let S : Matrix (Fin n) (Fin n) K :=
      materialize (Matrix.of fun i j => A' i.succ j.succ - l i * r j)
    let res := luAux rule n S
    (Perm.decomposeFin.symm (p, res.1),
     Matrix.of (vecCons (vecCons 1 0) fun i => vecCons (l (res.1 i)) (res.2.1 i)),
     Matrix.of (vecCons (vecCons a r) fun i => vecCons 0 (res.2.2 i)))

/-- The invariant proved by induction. -/
def LUSpec {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (res : Perm (Fin n) × Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K) : Prop :=
  A.submatrix res.1 id = res.2.1 * res.2.2 ∧ res.2.1.IsLowerTriangular ∧
    (∀ i, res.2.1 i i = 1) ∧ res.2.2.IsUpperTriangular

theorem luAux_spec (rule : PivotRule K) :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) K), LUSpec A (luAux rule n A)
  | 0, A => by
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i; exact i.elim0
    · intro i; exact i.elim0
    · intro i; exact i.elim0
    · intro i; exact i.elim0
  | n + 1, A => by
    -- name the pieces exactly as in the definition
    set p := rule.choose (fun i => A i 0) with hp
    set A' := A.submatrix (swap 0 p) id with hA'
    set a := A' 0 0 with ha
    set r : Fin n → K := fun j => A' 0 j.succ with hr
    set l : Fin n → K := fun i => A' i.succ 0 * a⁻¹ with hl
    set S : Matrix (Fin n) (Fin n) K :=
      materialize (Matrix.of fun i j => A' i.succ j.succ - l i * r j) with hS
    obtain ⟨ih1, ih2, ih3, ih4⟩ := luAux_spec rule n S
    set res := luAux rule n S with hres
    -- the pivot property: a zero pivot means a zero column
    have hcol : a = 0 → ∀ i, A' i 0 = 0 := by
      intro h0 i
      exact rule.spec (fun i => A i 0) (by simpa [ha, hA'] using h0) _
    have hlr : ∀ i, l i * a = A' i.succ 0 := by
      intro i
      by_cases h0 : a = 0
      · simp [hl, h0, hcol h0]
      · simp [hl, h0]
    have hSij : ∀ i j, S i j = A' i.succ j.succ - l i * r j := by
      intro i j; simp [hS]
    show LUSpec A (Perm.decomposeFin.symm (p, res.1),
      Matrix.of (vecCons (vecCons 1 0) fun i => vecCons (l (res.1 i)) (res.2.1 i)),
      Matrix.of (vecCons (vecCons a r) fun i => vecCons 0 (res.2.2 i)))
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine Matrix.ext fun i j => ?_
      dsimp only
      simp only [Matrix.mul_apply, Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · simp [ha, hA']
      · simp [hr, hA']
      · simp only [submatrix_apply, id, Perm.decomposeFin_symm_apply_succ, of_apply,
          cons_val_succ, cons_val_zero, mul_zero, Finset.sum_const_zero, add_zero]
        rw [hlr]
        rfl
      · have h := (congrFun (congrFun ih1 i) j).symm
        simp only [Matrix.mul_apply] at h
        simp only [submatrix_apply, id, Perm.decomposeFin_symm_apply_succ, of_apply,
          cons_val_succ, cons_val_zero] at h ⊢
        rw [h, hSij]
        simp [hr, hA']
    · intro i j hij
      dsimp only
      simp only [OrderDual.toDual_lt_toDual] at hij
      revert hij
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · simp
      · intro _; simp
      · intro h; exact absurd h (Fin.not_lt_zero _)
      · intro h
        simp only [of_apply, cons_val_succ]
        exact ih2 (by simpa using h)
    · intro i
      dsimp only
      refine Fin.cases ?_ (fun i => ?_) i
      · simp
      · simp [ih3 i]
    · intro i j hij
      dsimp only
      revert hij
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · simp
      · intro h; exact absurd h (Fin.not_lt_zero _)
      · intro _; simp
      · intro h
        simp only [of_apply, cons_val_succ]
        exact ih4 (by simpa using h)


/-! ## Public API -/

/-- LU with a given pivot rule. `lu rule A = (σ, L, U)`. -/
def lu (rule : PivotRule K) {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    Perm (Fin n) × Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K :=
  luAux rule n A

variable (rule : PivotRule K) {n : ℕ} (A : Matrix (Fin n) (Fin n) K)

/-- Row-permuted form: `P * A = L * U` with `P = σ.permMatrix`. -/
theorem lu_perm_mul :
    (lu rule A).1.permMatrix K * A = (lu rule A).2.1 * (lu rule A).2.2 := by
  rw [PEquiv.toMatrix_toPEquiv_mul]
  exact (luAux_spec rule n A).1

/-- `P` is a permutation matrix (by construction: it is `σ.permMatrix`), and its
transpose is its inverse. -/
theorem lu_perm_orthogonal :
    ((lu rule A).1.permMatrix K)ᵀ * (lu rule A).1.permMatrix K = 1 := by
  rw [transpose_permMatrix, PEquiv.toMatrix_toPEquiv_mul]
  ext i j
  simp [Matrix.one_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

theorem lu_L_lower : (lu rule A).2.1.IsLowerTriangular := (luAux_spec rule n A).2.1

theorem lu_L_diag (i : Fin n) : (lu rule A).2.1 i i = 1 := (luAux_spec rule n A).2.2.1 i

theorem lu_U_upper : (lu rule A).2.2.IsUpperTriangular := (luAux_spec rule n A).2.2.2

/-- scipy's convention: `A = P @ L @ U` where scipy's `P` is our `Pᵀ = (σ⁻¹).permMatrix`. -/
theorem lu_scipy :
    A = ((lu rule A).1⁻¹).permMatrix K * ((lu rule A).2.1 * (lu rule A).2.2) := by
  rw [← lu_perm_mul, PEquiv.toMatrix_toPEquiv_mul, PEquiv.toMatrix_toPEquiv_mul]
  ext i j
  simp

/-- `det A = sign σ * ∏ U i i`. -/
theorem lu_det :
    A.det = (Perm.sign (lu rule A).1 : K) * ∏ i, (lu rule A).2.2 i i := by
  have h := congrArg Matrix.det (lu_perm_mul rule A)
  rw [det_mul, det_mul, det_permutation,
    det_of_isLowerTriangular _ (lu_L_lower rule A),
    det_of_isUpperTriangular (lu_U_upper rule A)] at h
  simp only [lu_L_diag, Finset.prod_const_one, one_mul] at h
  rw [← h, ← mul_assoc]
  rcases Int.units_eq_one_or (Perm.sign (lu rule A).1) with hs | hs <;> simp [hs]

/-- If `A` is invertible every pivot is nonzero. -/
theorem lu_diag_ne_zero (hA : A.det ≠ 0) (i : Fin n) : (lu rule A).2.2 i i ≠ 0 := by
  intro h0
  apply hA
  rw [lu_det rule A, Finset.prod_eq_zero (f := fun j => (lu rule A).2.2 j j) (Finset.mem_univ i) h0, mul_zero]

end Libraries.scipy.LU
