import Mathlib
import Libraries.Linalg.Materialize
import Libraries.scipy.LUCore

/-!
# Rectangular LU with partial pivoting

For `A : Matrix (Fin m) (Fin n) K` let `k = min m n`. The same partial-pivoting
recursion as the square algorithm produces

* `σ : Perm (Fin m)`,
* `L : Matrix (Fin m) (Fin k) K`, unit lower-trapezoidal,
* `U : Matrix (Fin k) (Fin n) K`, upper-trapezoidal,

with `σ.permMatrix * A = L * U`. Square inputs keep the theorems in `LUCore`;
this file does not change `lu` / `luAux`.
-/

namespace Libraries.scipy.LU

open Matrix Equiv

variable {K : Type*} [Field K]

/-- Zeros strictly above the diagonal of a (possibly rectangular) matrix. -/
def LowerTrap {m k : ℕ} (L : Matrix (Fin m) (Fin k) K) : Prop :=
  ∀ i : Fin m, ∀ j : Fin k, (i : ℕ) < j.val → L i j = 0

/-- Zeros strictly below the diagonal of a (possibly rectangular) matrix. -/
def UpperTrap {k n : ℕ} (U : Matrix (Fin k) (Fin n) K) : Prop :=
  ∀ i : Fin k, ∀ j : Fin n, j.val < i.val → U i j = 0

/-- Diagonal entries of `L` are `1` (only the `k` columns that exist; `k ≤ m`). -/
def UnitDiag {m k : ℕ} (L : Matrix (Fin m) (Fin k) K) : Prop :=
  ∀ (j : Fin k) (hj : (j : ℕ) < m), L ⟨j.1, hj⟩ j = 1

/-- One rectangular factorization. `k` is proved equal to `min m n`. -/
structure RectLU (K : Type*) (m n : ℕ) where
  perm : Perm (Fin m)
  k : ℕ
  L : Matrix (Fin m) (Fin k) K
  U : Matrix (Fin k) (Fin n) K

def RectSpec {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) (r : RectLU K m n) : Prop :=
  r.k = min m n ∧ A.submatrix r.perm id = r.L * r.U ∧ LowerTrap r.L ∧ UnitDiag r.L ∧
    UpperTrap r.U

def luRectAux (rule : PivotRule K) :
    (m n : ℕ) → Matrix (Fin m) (Fin n) K → RectLU K m n
  | 0, _, _ =>
    { perm := 1, k := 0,
      L := Matrix.of fun i _ => Fin.elim0 i,
      U := Matrix.of fun i _ => Fin.elim0 i }
  | _ + 1, 0, _ =>
    { perm := 1, k := 0,
      L := Matrix.of fun _ j => Fin.elim0 j,
      U := Matrix.of fun i _ => Fin.elim0 i }
  | m + 1, n + 1, A =>
    let p := rule.choose (fun i => A i 0)
    let A' := A.submatrix (swap 0 p) id
    let a := A' 0 0
    let rrow : Fin n → K := fun j => A' 0 j.succ
    let l : Fin m → K := fun i => A' i.succ 0 * a⁻¹
    let S : Matrix (Fin m) (Fin n) K :=
      Libraries.Linalg.materialize (Matrix.of fun i j => A' i.succ j.succ - l i * rrow j)
    let res := luRectAux rule m n S
    { perm := Perm.decomposeFin.symm (p, res.perm),
      k := res.k + 1,
      L := Matrix.of (vecCons (vecCons 1 0) fun i => vecCons (l (res.perm i)) (res.L i)),
      U := Matrix.of (vecCons (vecCons a rrow) fun i => vecCons 0 (res.U i)) }

theorem luRectAux_spec (rule : PivotRule K) :
    ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) K), RectSpec A (luRectAux rule m n A)
  | 0, _, A => by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold luRectAux; simp
    · ext i; exact i.elim0
    · intro i; exact i.elim0
    · intro j; exact j.elim0
    · intro i; exact i.elim0
  | _ + 1, 0, A => by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold luRectAux; simp
    · ext i j; exact j.elim0
    · intro i j hij; exact j.elim0
    · intro j; exact j.elim0
    · intro i; exact i.elim0
  | m + 1, n + 1, A => by
    set p := rule.choose (fun i => A i 0) with hp
    set A' := A.submatrix (swap 0 p) id with hA'
    set a := A' 0 0 with ha
    set rrow : Fin n → K := fun j => A' 0 j.succ with hr
    set l : Fin m → K := fun i => A' i.succ 0 * a⁻¹ with hl
    set S : Matrix (Fin m) (Fin n) K :=
      Libraries.Linalg.materialize (Matrix.of fun i j => A' i.succ j.succ - l i * rrow j) with hS
    obtain ⟨ihk, ih1, ih2, ih3, ih4⟩ := luRectAux_spec rule m n S
    set res := luRectAux rule m n S with hres
    have hcol : a = 0 → ∀ i, A' i 0 = 0 := by
      intro h0 i
      exact rule.spec (fun i => A i 0) (by simpa [ha, hA'] using h0) _
    have hlr : ∀ i, l i * a = A' i.succ 0 := by
      intro i
      by_cases h0 : a = 0
      · simp [hl, h0, hcol h0]
      · simp [hl, h0]
    have hSij : ∀ i j, S i j = A' i.succ j.succ - l i * rrow j := by
      intro i j; simp [hS]
    let built : RectLU K (m + 1) (n + 1) :=
      { perm := Perm.decomposeFin.symm (p, res.perm),
        k := res.k + 1,
        L := Matrix.of (vecCons (vecCons 1 0) fun i => vecCons (l (res.perm i)) (res.L i)),
        U := Matrix.of (vecCons (vecCons a rrow) fun i => vecCons 0 (res.U i)) }
    have hbuilt : luRectAux rule (m + 1) (n + 1) A = built := by
      unfold luRectAux
      rfl
    rw [hbuilt]
    refine ⟨?k, ?mul, ?low, ?unit, ?up⟩
    case k =>
      rw [show built.k = res.k + 1 from rfl, ihk]
      omega
    case mul =>
      refine Matrix.ext fun i j => ?_
      simp only [built]
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · rw [Matrix.mul_apply, Fin.sum_univ_succ]
        simp [of_apply, cons_val_zero, cons_val_succ, ha, hA', mul_zero, Finset.sum_const_zero]
      · rw [Matrix.mul_apply, Fin.sum_univ_succ]
        simp [of_apply, cons_val_zero, cons_val_succ, hr, hA', mul_zero, Finset.sum_const_zero]
      · rw [Matrix.mul_apply, Fin.sum_univ_succ]
        simp only [submatrix_apply, id, Perm.decomposeFin_symm_apply_succ, of_apply,
          cons_val_succ, cons_val_zero, mul_zero, Finset.sum_const_zero, add_zero]
        rw [hlr]
        rfl
      · rw [Matrix.mul_apply, Fin.sum_univ_succ]
        have h := (congrFun (congrFun ih1 i) j).symm
        simp only [Matrix.mul_apply] at h
        simp only [submatrix_apply, id, Perm.decomposeFin_symm_apply_succ, of_apply,
          cons_val_succ, cons_val_zero] at h ⊢
        rw [h, hSij]
        simp [hr, hA']
    case low =>
      intro i j hij
      revert hij
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · simp [built]
      · intro _; simp [built]
      · intro h; exact absurd h (Nat.not_lt_zero _)
      · intro h
        simp only [built, of_apply, cons_val_succ]
        exact ih2 _ _ (Nat.succ_lt_succ_iff.mp h)
    case unit =>
      intro j hj
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
      · simp [built, of_apply, cons_val_zero]
      · have hj' : (j : ℕ) < m := by omega
        simpa [built, of_apply, cons_val_succ] using ih3 j hj'
    case up =>
      intro i j hij
      revert hij
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · simp [built]
      · intro h; exact absurd h (Nat.not_lt_zero _)
      · intro _; simp [built]
      · intro h
        simp only [built, of_apply, cons_val_succ]
        exact ih4 _ _ (Nat.succ_lt_succ_iff.mp h)

/-- Rectangular LU. `luRect rule A = (σ, k, L, U)` with `k = min m n` and
`σ.permMatrix * A = L * U`. -/
def luRect (rule : PivotRule K) {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) : RectLU K m n :=
  luRectAux rule m n A

variable (rule : PivotRule K) {m n : ℕ} (A : Matrix (Fin m) (Fin n) K)

theorem luRect_k : (luRect rule A).k = min m n := (luRectAux_spec rule m n A).1

theorem luRect_mul :
    A.submatrix (luRect rule A).perm id = (luRect rule A).L * (luRect rule A).U :=
  (luRectAux_spec rule m n A).2.1

theorem luRect_perm_mul :
    (luRect rule A).perm.permMatrix K * A = (luRect rule A).L * (luRect rule A).U := by
  rw [PEquiv.toMatrix_toPEquiv_mul]
  exact luRect_mul rule A

theorem luRect_L_lower : LowerTrap (luRect rule A).L := (luRectAux_spec rule m n A).2.2.1

theorem luRect_L_unit : UnitDiag (luRect rule A).L := (luRectAux_spec rule m n A).2.2.2.1

theorem luRect_U_upper : UpperTrap (luRect rule A).U := (luRectAux_spec rule m n A).2.2.2.2

/-- scipy's layout: `A = P L U` with `P = (σ⁻¹).permMatrix`. -/
theorem luRect_scipy :
    A = ((luRect rule A).perm⁻¹).permMatrix K *
      ((luRect rule A).L * (luRect rule A).U) := by
  rw [← luRect_perm_mul, PEquiv.toMatrix_toPEquiv_mul, PEquiv.toMatrix_toPEquiv_mul]
  ext i j
  simp

end Libraries.scipy.LU
