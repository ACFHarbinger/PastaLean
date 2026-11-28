import Mathlib
import Libraries.numpy.CholeskyCore

/-!
# QR decomposition (provable twin)

* **Householder QR over `ℝ`** (`hhAux`, `qrFull`, `qrThin`), with LAPACK's `dlarfg` sign
  convention, so the signs are the ones numpy and scipy return. It works for any shape and
  any rank:
  * full: `A = Q R`, with `QᵀQ = 1` (`m × m`) and `R` upper-trapezoidal (`qrFull_spec`);
  * thin (`n ≤ m`): `Q` is `m × n` with orthonormal columns and `R` is `n × n`
    upper-triangular (`qrThin_spec`).
* **Uniqueness** (`qr_unique`, `qr_existsUnique`): a QR with orthonormal columns and an
  upper-triangular `R` with positive diagonal is unique. The proof goes through Cholesky
  uniqueness for `AᵀA = RᵀR`.
* **numpy's signs** (`qrThin_eq_signs`): for full column rank, numpy's factors are the
  positive QR multiplied by a `±1` diagonal.
* **Link to Cholesky** (`qr_R_eq_chol`): the positive `R` is `(chol (AᵀA))ᵀ`.
* **Square-root-free Gram–Schmidt** over any ordered field (`gs`, computable on `ℚ`):
  `A = Q' R'` with `R'` unit upper-triangular and `Q'ᵀQ'` diagonal, for any rank
  (`gs_spec`). Normalising it gives the positive QR (`gsQR_spec`, `gsQR_eq_qrPos`).
-/

set_option linter.unusedSectionVars false

namespace Libraries.numpy.QR

open Matrix

section GramSchmidt

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Store a rectangular matrix's entries in a table (mathematically the identity). -/
def materializeR {m n : ℕ} (M : Matrix (Fin m) (Fin n) K) : Matrix (Fin m) (Fin n) K :=
  let t := Vector.ofFn fun i => Vector.ofFn fun j => M i j
  Matrix.of fun i j => (t.get i).get j

@[simp] theorem materializeR_eq {m n : ℕ} (M : Matrix (Fin m) (Fin n) K) :
    materializeR M = M := by
  ext i j; simp [materializeR]

/-- Column `k` of a matrix. -/
abbrev col' {m n : ℕ} (Q : Matrix (Fin m) (Fin n) K) (k : Fin n) : Fin m → K := fun i => Q i k

/-- Gram–Schmidt coefficient `⟨q_k, a⟩ / ⟨q_k, q_k⟩` (`0` if `q_k = 0`). -/
def gsCoef {m n : ℕ} (Q : Matrix (Fin m) (Fin n) K) (a : Fin m → K) (k : Fin n) : K :=
  (col' Q k ⬝ᵥ a) / (col' Q k ⬝ᵥ col' Q k)

/-- **Unnormalised (classical) Gram–Schmidt**, square-root free, column by column:
`A = Q' R'` with `R'` unit upper-triangular and the columns of `Q'` pairwise orthogonal.
Works for *any* `A` (rank-deficient columns give zero columns of `Q'`). Computable on `ℚ`. -/
def gsAux {m : ℕ} : (n : ℕ) → Matrix (Fin m) (Fin n) K →
    Matrix (Fin m) (Fin n) K × Matrix (Fin n) (Fin n) K
  | 0, A => (A, 1)
  | n + 1, A =>
    let r := gsAux n (Matrix.of fun i j => A i j.castSucc)
    let Q0 := materializeR r.1
    let a : Fin m → K := fun i => A i (Fin.last n)
    let c : Fin n → K := fun k => gsCoef Q0 a k
    let q : Fin m → K := a - ∑ k, c k • col' Q0 k
    (Matrix.of fun i j => Fin.lastCases (q i) (fun j' => Q0 i j') j,
     Matrix.of fun i j => Fin.lastCases (Fin.lastCases 1 (fun _ => 0) j)
       (fun i' => Fin.lastCases (c i') (fun j' => r.2 i' j') j) i)

/-- What Gram–Schmidt satisfies. -/
def GSSpec {m n : ℕ} (A : Matrix (Fin m) (Fin n) K)
    (r : Matrix (Fin m) (Fin n) K × Matrix (Fin n) (Fin n) K) : Prop :=
  A = r.1 * r.2 ∧ r.2.IsUpperTriangular ∧ (∀ i, r.2 i i = 1) ∧
  ∀ k l, k ≠ l → col' r.1 k ⬝ᵥ col' r.1 l = 0

theorem gsAux_spec {m : ℕ} : ∀ (n : ℕ) (A : Matrix (Fin m) (Fin n) K), GSSpec A (gsAux n A)
  | 0, A => ⟨by ext i j; exact j.elim0, fun i => i.elim0, fun i => i.elim0, fun k => k.elim0⟩
  | n + 1, A => by
    obtain ⟨h1, h2, h3, h4⟩ := gsAux_spec n (Matrix.of fun i j => A i j.castSucc)
    set r := gsAux n (Matrix.of fun i j => A i j.castSucc) with hr
    set a : Fin m → K := fun i => A i (Fin.last n) with ha
    set c : Fin n → K := fun k => gsCoef r.1 a k with hc
    set q : Fin m → K := a - ∑ k, c k • col' r.1 k with hq
    -- the new column is orthogonal to the old ones
    have horth : ∀ k, col' r.1 k ⬝ᵥ q = 0 := by
      intro k
      have hsum : col' r.1 k ⬝ᵥ (∑ l, c l • col' r.1 l) = c k * (col' r.1 k ⬝ᵥ col' r.1 k) := by
        rw [dotProduct_sum, Finset.sum_eq_single k]
        · rw [dotProduct_smul, smul_eq_mul]
        · intro l _ hl; rw [dotProduct_smul, h4 k l (Ne.symm hl), smul_zero]
        · simp
      rw [hq, dotProduct_sub, hsum]
      by_cases h0 : col' r.1 k ⬝ᵥ col' r.1 k = 0
      · have hz : col' r.1 k = 0 := dotProduct_self_eq_zero.mp h0
        rw [hz]; simp
      · simp only [hc, gsCoef]; field_simp; ring
    simp only [gsAux, materializeR_eq, GSSpec, ← hr, ← ha, ← hc, ← hq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.of_apply, Fin.lastCases_last,
          Fin.lastCases_castSucc, mul_one]
        have : q i = a i - ∑ k, c k * r.1 i k := by simp [hq, Finset.sum_apply]
        rw [this]; simp only [ha]
        rw [← sub_eq_zero]; simp only [mul_comm (r.1 i _)]; ring_nf
      · have := congrFun (congrFun h1 i) j'
        simp only [Matrix.of_apply, Matrix.mul_apply] at this
        simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.of_apply, Fin.lastCases_last,
          Fin.lastCases_castSucc, mul_zero, add_zero]
        exact this
    · intro i j hij
      refine Fin.lastCases (fun hij => ?_) (fun i' hij => ?_) i hij
      · refine Fin.lastCases (fun h => absurd h (lt_irrefl _)) (fun j' _ => ?_) j hij
        simp
      · refine Fin.lastCases (fun h => ?_) (fun j' hij => ?_) j hij
        · exact absurd h (not_lt.mpr (Fin.le_last _))
        · simpa using h2 (Fin.castSucc_lt_castSucc_iff.mp hij)
    · intro i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp
      · simpa using h3 i'
    · have hcolL : col' (Matrix.of fun i j => Fin.lastCases (q i) (fun j' => r.1 i j') j :
          Matrix (Fin m) (Fin (n+1)) K) (Fin.last n) = q := by funext i; simp
      have hcolC : ∀ k, col' (Matrix.of fun i j => Fin.lastCases (q i) (fun j' => r.1 i j') j :
          Matrix (Fin m) (Fin (n+1)) K) k.castSucc = col' r.1 k := by intro k; funext i; simp
      intro k l hkl
      refine Fin.lastCases ?_ (fun k' => ?_) k hkl <;> refine Fin.lastCases ?_ (fun l' => ?_) l
      · intro h; exact absurd rfl h
      · intro _; rw [hcolL, hcolC, dotProduct_comm]; exact horth l'
      · intro _; rw [hcolL, hcolC]; exact horth k'
      · intro h; rw [hcolC, hcolC]; exact h4 k' l' (fun e => h (by rw [e]))

/-- `gs A = (Q', R')`. -/
def gs {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) : Matrix (Fin m) (Fin n) K × Matrix (Fin n) (Fin n) K :=
  gsAux n A

theorem gs_spec {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) :
    A = (gs A).1 * (gs A).2 ∧ (gs A).2.IsUpperTriangular ∧ (∀ i, (gs A).2 i i = 1) ∧
    (gs A).1ᵀ * (gs A).1 = diagonal fun k => col' (gs A).1 k ⬝ᵥ col' (gs A).1 k := by
  obtain ⟨h1, h2, h3, h4⟩ := gsAux_spec n A
  refine ⟨h1, h2, h3, ?_⟩
  ext k l
  by_cases hkl : k = l
  · subst hkl; simp [Matrix.mul_apply, dotProduct, gs]
  · rw [diagonal_apply_ne _ hkl]
    have := h4 k l hkl
    simpa [Matrix.mul_apply, dotProduct, gs] using this

end GramSchmidt

/-! ## Householder reflector, LAPACK `dlarfg` sign convention -/

/-- Squared norm of the tail `x 1, …, x m`. -/
noncomputable def tailSq {m : ℕ} (x : Fin (m + 1) → ℝ) : ℝ := ∑ i : Fin m, x i.succ ^ 2

/-- `β` of `dlarfg`: `x 0` if the tail is zero (no reflection), else `-sign(x 0) * ‖x‖`. -/
noncomputable def hhBeta {m : ℕ} (x : Fin (m + 1) → ℝ) : ℝ :=
  if tailSq x = 0 then x 0
  else if 0 ≤ x 0 then -√(x 0 ^ 2 + tailSq x) else √(x 0 ^ 2 + tailSq x)

/-- Householder vector `v = x - β e₀` (zero when the tail is zero). -/
noncomputable def hhVec {m : ℕ} (x : Fin (m + 1) → ℝ) : Fin (m + 1) → ℝ :=
  fun i => if i = 0 then x 0 - hhBeta x else x i

/-- `H = I - (2 / vᵀv) v vᵀ` (the identity when `v = 0`). -/
noncomputable def hhMat {m : ℕ} (x : Fin (m + 1) → ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  1 - (2 / (hhVec x ⬝ᵥ hhVec x)) • vecMulVec (hhVec x) (hhVec x)

theorem reflector_transpose {k : ℕ} (v : Fin k → ℝ) :
    (1 - (2 / (v ⬝ᵥ v)) • vecMulVec v v)ᵀ = 1 - (2 / (v ⬝ᵥ v)) • vecMulVec v v := by
  rw [transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec]

theorem reflector_mul_self {k : ℕ} (v : Fin k → ℝ) :
    (1 - (2 / (v ⬝ᵥ v)) • vecMulVec v v) * (1 - (2 / (v ⬝ᵥ v)) • vecMulVec v v) = 1 := by
  have hP : vecMulVec v v * vecMulVec v v = (v ⬝ᵥ v) • vecMulVec v v := by
    ext i j; simp [vecMulVec_apply, Matrix.mul_apply, dotProduct, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro x _; ring
  rw [sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.smul_mul, Matrix.mul_smul, hP, smul_smul]
  by_cases h : v ⬝ᵥ v = 0
  · simp [h]
  · have : 2 / (v ⬝ᵥ v) * (2 / (v ⬝ᵥ v)) * (v ⬝ᵥ v) = 2 / (v ⬝ᵥ v) + 2 / (v ⬝ᵥ v) := by
      field_simp; ring
    rw [smul_smul, this, add_smul]; abel

theorem hhMat_orth {m : ℕ} (x : Fin (m + 1) → ℝ) : (hhMat x)ᵀ * hhMat x = 1 := by
  rw [hhMat, reflector_transpose, reflector_mul_self]

theorem hhMat_mul_self {m : ℕ} (x : Fin (m + 1) → ℝ) : hhMat x * hhMat x = 1 :=
  reflector_mul_self _

theorem tailSq_nonneg {m : ℕ} (x : Fin (m + 1) → ℝ) : 0 ≤ tailSq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem tail_zero {m : ℕ} (x : Fin (m + 1) → ℝ) (h : tailSq x = 0) (i : Fin m) : x i.succ = 0 := by
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (x (Fin.succ i)))).mp h i
    (Finset.mem_univ _)
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this

/-- **The reflector zeroes the tail:** `(H x) (i+1) = 0`. -/
theorem hhMat_mulVec_succ {m : ℕ} (x : Fin (m + 1) → ℝ) (i : Fin m) :
    (hhMat x *ᵥ x) i.succ = 0 := by
  set v := hhVec x with hv
  have hmv : (hhMat x *ᵥ x) i.succ = x i.succ - ((2 / (v ⬝ᵥ v)) * (v ⬝ᵥ x)) * v i.succ := by
    simp only [hhMat, ← hv, mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply,
      vecMulVec_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, Matrix.one_apply, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    congr 1
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro k _; ring
  rw [hmv]
  have hvs : v i.succ = x i.succ := by simp [hv, hhVec, Fin.succ_ne_zero]
  by_cases hT : tailSq x = 0
  · simp [hvs, tail_zero x hT i]
  · have hTp : 0 < tailSq x := lt_of_le_of_ne (tailSq_nonneg x) (Ne.symm hT)
    set β := hhBeta x with hβ
    set S := x 0 ^ 2 + tailSq x with hS
    have hsq : β ^ 2 = S := by
      have hS0 : 0 ≤ S := by positivity
      simp only [hβ, hhBeta, hT, ite_false]
      split_ifs
      · rw [neg_sq, Real.sq_sqrt hS0]
      · rw [Real.sq_sqrt hS0]
    have hβx : 0 ≤ -(β * x 0) := by
      have hs := Real.sqrt_nonneg S
      simp only [hβ, hhBeta, hT, ite_false]
      split_ifs with h0
      · nlinarith
      · push Not at h0; nlinarith
    have hvx : v ⬝ᵥ x = S - β * x 0 := by
      simp only [dotProduct, Fin.sum_univ_succ, hv, hhVec, ↓reduceIte, Fin.succ_ne_zero,
        ← hβ]
      simp only [hS, tailSq]; ring_nf
    have hvv : v ⬝ᵥ v = 2 * (v ⬝ᵥ x) := by
      rw [hvx]
      simp only [dotProduct, Fin.sum_univ_succ, hv, hhVec, ↓reduceIte, Fin.succ_ne_zero,
        ← hβ]
      have : (x 0 - β) * (x 0 - β) = x 0 ^ 2 - 2 * β * x 0 + β ^ 2 := by ring
      rw [this, hsq]; simp only [hS, tailSq]; ring_nf
    have hpos : 0 < v ⬝ᵥ x := by rw [hvx]; nlinarith [sq_nonneg (x 0)]
    have : 2 / (v ⬝ᵥ v) * (v ⬝ᵥ x) = 1 := by rw [hvv]; field_simp
    simp [this, hvs]


/-- Embed an `m × m` matrix as the lower-right block of `diag(1, Q)`. -/
def blk1 {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j => Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun i' => Fin.cases 0 (Q i') j) i

@[simp] theorem blk1_zero_zero {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) : blk1 Q 0 0 = 1 := rfl
@[simp] theorem blk1_zero_succ {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) (j : Fin m) :
    blk1 Q 0 j.succ = 0 := rfl
@[simp] theorem blk1_succ_zero {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    blk1 Q i.succ 0 = 0 := rfl
@[simp] theorem blk1_succ_succ {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    blk1 Q i.succ j.succ = Q i j := rfl

theorem blk1_orth {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ} (h : Qᵀ * Q = 1) :
    (blk1 Q)ᵀ * blk1 Q = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
  · simp [Matrix.mul_apply, Fin.sum_univ_succ]
  · simp [Matrix.mul_apply, Fin.sum_univ_succ, (Fin.succ_ne_zero j').symm]
  · simp [Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero]
  · have := congrFun (congrFun h i') j'
    simpa [Matrix.mul_apply, Matrix.one_apply, Fin.succ_inj, Fin.sum_univ_succ] using this

/-- **Householder QR**, recursive, full form: `A = Q * R` with `Q` orthogonal (`m × m`) and
`R` upper-trapezoidal (`m × n`). Column `0` is reflected onto `β e₀` (LAPACK `dlarfg`), then
the lower-right block of `H A` is factored recursively. -/
noncomputable def hhAux : (m n : ℕ) → Matrix (Fin m) (Fin n) ℝ →
    Matrix (Fin m) (Fin m) ℝ × Matrix (Fin m) (Fin n) ℝ
  | 0, _, A => (1, A)
  | _ + 1, 0, A => (1, A)
  | m + 1, n + 1, A =>
    let H := hhMat (fun i => A i 0)
    let B := H * A
    let r := hhAux m n (Matrix.of fun i j => B i.succ j.succ)
    (H * blk1 r.1, Matrix.of fun i j => Fin.cases (B 0 j) (fun i' => Fin.cases 0 (r.2 i') j) i)

/-- What the full QR satisfies. Upper-trapezoidal: `R i j = 0` for `j < i`. -/
def QRFullSpec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (r : Matrix (Fin m) (Fin m) ℝ × Matrix (Fin m) (Fin n) ℝ) : Prop :=
  A = r.1 * r.2 ∧ r.1ᵀ * r.1 = 1 ∧ ∀ (i : Fin m) (j : Fin n), (j : ℕ) < i → r.2 i j = 0

theorem hhAux_spec : ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ), QRFullSpec A (hhAux m n A)
  | 0, _, A => by
    refine ⟨?_, ?_, fun i => i.elim0⟩
    · ext i; exact i.elim0
    · simp [hhAux]
  | _ + 1, 0, A => by
    refine ⟨by simp [hhAux], by simp [hhAux], fun _ j => j.elim0⟩
  | m + 1, n + 1, A => by
    obtain ⟨h1, h2, h3⟩ := hhAux_spec m n (Matrix.of fun i j => (hhMat (fun i => A i 0) * A) i.succ j.succ)
    set H := hhMat (fun i => A i 0) with hH
    set B := H * A with hB
    set r := hhAux m n (Matrix.of fun i j => B i.succ j.succ) with hr
    have hcol : ∀ i : Fin m, B i.succ 0 = 0 := by
      intro i
      have := hhMat_mulVec_succ (fun i => A i 0) i
      simpa [hB, Matrix.mul_apply, mulVec, dotProduct] using this
    simp only [hhAux, QRFullSpec]
    refine ⟨?_, ?_, ?_⟩
    · -- A = H * (blk1 Q' * R) and blk1 Q' * R = B
      have hBR : blk1 r.1 * (Matrix.of fun i j => Fin.cases (B 0 j)
          (fun i' => Fin.cases 0 (r.2 i') j) i : Matrix (Fin (m+1)) (Fin (n+1)) ℝ) = B := by
        ext i j
        refine Fin.cases ?_ (fun i' => ?_) i
        · simp [Matrix.mul_apply, Fin.sum_univ_succ]
        · refine Fin.cases ?_ (fun j' => ?_) j
          · simp [Matrix.mul_apply, Fin.sum_univ_succ, hcol]
          · have := congrFun (congrFun h1 i') j'
            simp only [Matrix.of_apply, Matrix.mul_apply] at this
            simp [Matrix.mul_apply, Fin.sum_univ_succ, this]
      rw [Matrix.mul_assoc, hBR, hB, ← Matrix.mul_assoc, hH, hhMat_mul_self, Matrix.one_mul]
    · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Hᵀ, hH, hhMat_orth,
        Matrix.one_mul, blk1_orth h2]
    · intro i j hij
      refine Fin.cases (fun h => absurd h (Nat.not_lt_zero _)) (fun i' hij => ?_) i hij
      refine Fin.cases (fun _ => by simp) (fun j' hij => ?_) j hij
      simp only [Fin.val_succ, Nat.add_lt_add_iff_right] at hij
      simpa using h3 i' j' hij


/-! ## Full and reduced QR (numpy / scipy shapes) -/

/-- `scipy.linalg.qr` default (`mode='full'`): `Q` is `m × m`, `R` is `m × n`. -/
noncomputable def qrFull {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin m) ℝ × Matrix (Fin m) (Fin n) ℝ := hhAux m n A

/-- Thin QR for `n ≤ m` (what `numpy.linalg.qr` returns in its default `mode='reduced'` when
`m ≥ n`): the first `n` columns of the full `Q` and the first `n` rows of the full `R`. For
`m < n` numpy's reduced QR *is* the full one. -/
noncomputable def qrThin {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (h : n ≤ m) :
    Matrix (Fin m) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ :=
  ((qrFull A).1.submatrix id (Fin.castLE h), (qrFull A).2.submatrix (Fin.castLE h) id)

theorem qrFull_spec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    A = (qrFull A).1 * (qrFull A).2 ∧ (qrFull A).1ᵀ * (qrFull A).1 = 1 ∧
    ∀ (i : Fin m) (j : Fin n), (j : ℕ) < i → (qrFull A).2 i j = 0 :=
  hhAux_spec m n A

/-- **Thin QR** (any rank): `A = Q R`, `Q` (`m × n`) has orthonormal columns, `R` (`n × n`)
is upper-triangular. -/
theorem qrThin_spec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (h : n ≤ m) :
    A = (qrThin A h).1 * (qrThin A h).2 ∧ (qrThin A h).1ᵀ * (qrThin A h).1 = 1 ∧
    (qrThin A h).2.IsUpperTriangular := by
  obtain ⟨h1, h2, h3⟩ := qrFull_spec A
  refine ⟨?_, ?_, fun i j hij => h3 _ _ (by simpa using hij)⟩
  · ext i j
    conv_lhs => rw [h1]
    simp only [qrThin, Matrix.mul_apply, Matrix.submatrix_apply, id]
    symm
    apply Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective _)
    · intro l hl
      have hk : n ≤ (l : ℕ) := by
        by_contra hc; push Not at hc
        exact hl ⟨⟨l, hc⟩, rfl⟩
      have : (j : ℕ) < l := by have := j.2; omega
      rw [h3 l j this, mul_zero]
    · intro l; rfl
  · ext a b
    have := congrFun (congrFun h2 (Fin.castLE h a)) (Fin.castLE h b)
    simpa [qrThin, Matrix.mul_apply, Matrix.one_apply, Fin.castLE_inj] using this

/-! ## Uniqueness, via Cholesky -/

theorem upper_det_unit {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsUpperTriangular)
    (hd : ∀ i, R i i ≠ 0) : IsUnit R.det := by
  rw [det_of_isUpperTriangular hR, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => hd i

/-- **Uniqueness of the positive QR.** If `Q₁ R₁ = Q₂ R₂` with orthonormal columns and
upper-triangular `Rᵢ` with positive diagonal, the factors coincide. (No rank hypothesis:
a positive diagonal already forces full column rank.) The proof is Cholesky uniqueness for
`AᵀA = R₁ᵀR₁ = R₂ᵀR₂`. -/
theorem qr_unique {m n : ℕ} {Q₁ Q₂ : Matrix (Fin m) (Fin n) ℝ} {R₁ R₂ : Matrix (Fin n) (Fin n) ℝ}
    (hQ₁ : Q₁ᵀ * Q₁ = 1) (hQ₂ : Q₂ᵀ * Q₂ = 1)
    (hR₁ : R₁.IsUpperTriangular) (hR₂ : R₂.IsUpperTriangular)
    (hd₁ : ∀ i, 0 < R₁ i i) (hd₂ : ∀ i, 0 < R₂ i i) (h : Q₁ * R₁ = Q₂ * R₂) :
    Q₁ = Q₂ ∧ R₁ = R₂ := by
  have hG : R₁ᵀ * R₁ = R₂ᵀ * R₂ := by
    have e1 : (Q₁ * R₁)ᵀ * (Q₁ * R₁) = R₁ᵀ * R₁ := by
      rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q₁ᵀ, hQ₁, Matrix.one_mul]
    have e2 : (Q₂ * R₂)ᵀ * (Q₂ * R₂) = R₂ᵀ * R₂ := by
      rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q₂ᵀ, hQ₂, Matrix.one_mul]
    rw [← e1, ← e2, h]
  have hR : R₁ = R₂ := by
    have := Libraries.numpy.Cholesky.cholesky_unique (K := ℝ) (L := R₁ᵀ) (M := R₂ᵀ)
      hR₁.transpose hR₂.transpose (fun i => hd₁ i) (fun i => hd₂ i)
      (by simpa using hG)
    simpa using congrArg Matrix.transpose this
  subst hR
  refine ⟨?_, rfl⟩
  have hu := upper_det_unit hR₁ (fun i => (hd₁ i).ne')
  calc Q₁ = Q₁ * R₁ * R₁⁻¹ := (Matrix.mul_nonsing_inv_cancel_right _ _ hu).symm
    _ = Q₂ * R₁ * R₁⁻¹ := by rw [h]
    _ = Q₂ := Matrix.mul_nonsing_inv_cancel_right _ _ hu


/-- Any QR with orthonormal columns has the same Gram matrix: `AᵀA = RᵀR`. -/
theorem gram_eq_of_qr {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {Q : Matrix (Fin m) (Fin k) ℝ}
    {R : Matrix (Fin k) (Fin n) ℝ} (hA : A = Q * R) (hQ : Qᵀ * Q = 1) : Aᵀ * A = Rᵀ * R := by
  rw [hA, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ, hQ, Matrix.one_mul]

/-- `R₀₀² = ‖a₀‖²`: the first diagonal entry of `R` is the norm of the first column, up to sign. -/
theorem qrThin_R00 {m n : ℕ} (A : Matrix (Fin m) (Fin (n + 1)) ℝ) (h : n + 1 ≤ m) :
    (qrThin A h).2 0 0 * (qrThin A h).2 0 0 = ∑ i, A i 0 * A i 0 := by
  obtain ⟨h1, h2, h3⟩ := qrThin_spec A h
  have := congrFun (congrFun (gram_eq_of_qr h1 h2) 0) 0
  simp only [Matrix.mul_apply, transpose_apply] at this
  rw [this, Fin.sum_univ_succ]
  have : ∀ i : Fin n, (qrThin A h).2 i.succ 0 = 0 := fun i => h3 (Fin.succ_pos i)
  simp [this]

/-! ## numpy's signs, and the link to Cholesky -/

/-- Full column rank ⇒ the Householder `R` has a nonzero diagonal. -/
theorem qrThin_diag_ne_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (h : n ≤ m)
    (hA : Function.Injective A.mulVec) (i : Fin n) : (qrThin A h).2 i i ≠ 0 := by
  obtain ⟨h1, -, h3⟩ := qrThin_spec A h
  intro h0
  have hdet : (qrThin A h).2.det = 0 := by
    rw [det_of_isUpperTriangular h3]
    exact Finset.prod_eq_zero (Finset.mem_univ i) h0
  obtain ⟨v, hv, hRv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  apply hv
  apply hA
  rw [h1, ← Matrix.mulVec_mulVec, hRv, Matrix.mulVec_zero, Matrix.mulVec_zero]

/-- Sign vector making the diagonal of `R` positive. -/
noncomputable def qrSigns {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (h : n ≤ m) : Fin n → ℝ :=
  fun i => if 0 < (qrThin A h).2 i i then 1 else -1

theorem qrSigns_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (h : n ≤ m) :
    diagonal (qrSigns A h) * diagonal (qrSigns A h) = 1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext i; simp only [qrSigns]; split_ifs <;> norm_num

/-- **Positive QR** (full column rank): flip the signs of numpy's factors. -/
noncomputable def qrPos {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (h : n ≤ m) :
    Matrix (Fin m) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ :=
  ((qrThin A h).1 * diagonal (qrSigns A h), diagonal (qrSigns A h) * (qrThin A h).2)

theorem qrPos_spec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (h : n ≤ m)
    (hA : Function.Injective A.mulVec) :
    A = (qrPos A h).1 * (qrPos A h).2 ∧ (qrPos A h).1ᵀ * (qrPos A h).1 = 1 ∧
    (qrPos A h).2.IsUpperTriangular ∧ ∀ i, 0 < (qrPos A h).2 i i := by
  obtain ⟨h1, h2, h3⟩ := qrThin_spec A h
  have hS := qrSigns_sq A h
  refine ⟨?_, ?_, ?_, fun i => ?_⟩
  · rw [qrPos, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _), hS, Matrix.one_mul]; exact h1
  · rw [qrPos, transpose_mul, diagonal_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc _ (qrThin A h).1,
      h2, Matrix.one_mul, hS]
  · exact (blockTriangular_diagonal _).mul h3
  · have hne := qrThin_diag_ne_zero A h hA i
    simp only [qrPos, diagonal_mul, qrSigns]
    split_ifs with hp
    · simpa using hp
    · push Not at hp; simp only [neg_mul, one_mul, neg_pos]; exact lt_of_le_of_ne hp hne

/-- **numpy's `qr` is the positive QR up to column signs.** For full column rank, if
`A = Q' R'` is *any* QR with orthonormal columns and positive upper-triangular `R'`, then
numpy's (Householder) factors are `Q' S` and `S R'` for a diagonal `S` of `±1`s. -/
theorem qrThin_eq_signs {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (h : n ≤ m)
    (hA : Function.Injective A.mulVec) {Q' : Matrix (Fin m) (Fin n) ℝ}
    {R' : Matrix (Fin n) (Fin n) ℝ} (hQ' : Q'ᵀ * Q' = 1) (hR' : R'.IsUpperTriangular)
    (hd' : ∀ i, 0 < R' i i) (hAQR : A = Q' * R') :
    ∃ s : Fin n → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
      (qrThin A h).1 = Q' * diagonal s ∧ (qrThin A h).2 = diagonal s * R' := by
  obtain ⟨p1, p2, p3, p4⟩ := qrPos_spec A h hA
  obtain ⟨e1, e2⟩ := qr_unique p2 hQ' p3 hR' p4 hd' (p1.symm.trans hAQR)
  have hS := qrSigns_sq A h
  refine ⟨qrSigns A h, fun i => by simp only [qrSigns]; split_ifs <;> simp, ?_, ?_⟩
  · rw [← e1, qrPos, Matrix.mul_assoc, hS, Matrix.mul_one]
  · rw [← e2, qrPos, ← Matrix.mul_assoc, hS, Matrix.one_mul]

/-- Full column rank ⇒ `AᵀA` is positive definite. -/
theorem gram_posDef {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (hA : Function.Injective A.mulVec) :
    (Aᵀ * A).PosDef := by
  have := Matrix.PosDef.conjTranspose_mul_self A hA
  rwa [conjTranspose_eq_transpose_of_trivial] at this

/-- **QR ↔ Cholesky.** The `R` of a positive QR is the transposed Cholesky factor of `AᵀA`. -/
theorem qr_R_eq_chol {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (hA : Function.Injective A.mulVec)
    {Q' : Matrix (Fin m) (Fin n) ℝ} {R' : Matrix (Fin n) (Fin n) ℝ} (hQ' : Q'ᵀ * Q' = 1)
    (hR' : R'.IsUpperTriangular) (hd' : ∀ i, 0 < R' i i) (hAQR : A = Q' * R') :
    R' = (Libraries.numpy.Cholesky.chol (Aᵀ * A))ᵀ := by
  have hG : Aᵀ * A = R'ᵀ * R'ᵀᵀ := by
    rw [transpose_transpose, hAQR, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q'ᵀ, hQ',
      Matrix.one_mul]
  have := Libraries.numpy.Cholesky.chol_unique _ (gram_posDef A hA) R'ᵀ hR'.transpose
    (fun i => hd' i) hG
  rw [← this, transpose_transpose]

/-- Existence + uniqueness in one statement: for full column rank and `n ≤ m` there is
exactly one QR with orthonormal columns and positive upper-triangular `R`. -/
theorem qr_existsUnique {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (h : n ≤ m)
    (hA : Function.Injective A.mulVec) :
    ∃! QR : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ,
      A = QR.1 * QR.2 ∧ QR.1ᵀ * QR.1 = 1 ∧ QR.2.IsUpperTriangular ∧ ∀ i, 0 < QR.2 i i := by
  refine ⟨qrPos A h, qrPos_spec A h hA, fun QR ⟨a1, a2, a3, a4⟩ => ?_⟩
  obtain ⟨p1, p2, p3, p4⟩ := qrPos_spec A h hA
  obtain ⟨e1, e2⟩ := qr_unique a2 p2 a3 p3 a4 p4 (a1.symm.trans p1)
  exact Prod.ext e1 e2


/-! ## Gram–Schmidt over `ℝ`: normalising gives the positive QR -/

theorem gs_diag_pos {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (hA : Function.Injective A.mulVec)
    (k : Fin n) : 0 < col' (gs A).1 k ⬝ᵥ col' (gs A).1 k := by
  obtain ⟨h1, h2, h3, h4⟩ := gs_spec A
  have hu : IsUnit (gs A).2.det := by
    rw [det_of_isUpperTriangular h2, isUnit_iff_ne_zero]; simp [h3]
  have hQ : (gs A).1 = A * (gs A).2⁻¹ := by
    calc (gs A).1 = (gs A).1 * (gs A).2 * (gs A).2⁻¹ :=
          (Matrix.mul_nonsing_inv_cancel_right _ _ hu).symm
      _ = A * (gs A).2⁻¹ := by rw [← h1]
  have hinj : Function.Injective ((gs A).2⁻¹).mulVec := by
    rw [mulVec_injective_iff_isUnit, isUnit_iff_isUnit_det, isUnit_nonsing_inv_det_iff]; exact hu
  have hpd := (gram_posDef A hA).conjTranspose_mul_mul_same hinj
  have e : ((gs A).2⁻¹)ᴴ * (Aᵀ * A) * (gs A).2⁻¹ = (gs A).1ᵀ * (gs A).1 := by
    rw [conjTranspose_eq_transpose_of_trivial, hQ, transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [e, h4] at hpd
  simpa using hpd.diag_pos (i := k)

/-- Normalised Gram–Schmidt: `Q = Q' D^{-1/2}`, `R = D^{1/2} R'`, `D = diag ‖q_k‖²`. -/
noncomputable def gsQR {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ :=
  ((gs A).1 * diagonal (fun k => (√(col' (gs A).1 k ⬝ᵥ col' (gs A).1 k))⁻¹),
   diagonal (fun k => √(col' (gs A).1 k ⬝ᵥ col' (gs A).1 k)) * (gs A).2)

/-- **Gram–Schmidt QR** (full column rank): a positive QR. -/
theorem gsQR_spec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (hA : Function.Injective A.mulVec) :
    A = (gsQR A).1 * (gsQR A).2 ∧ (gsQR A).1ᵀ * (gsQR A).1 = 1 ∧
    (gsQR A).2.IsUpperTriangular ∧ ∀ i, 0 < (gsQR A).2 i i := by
  obtain ⟨h1, h2, h3, h4⟩ := gs_spec A
  have hd := gs_diag_pos A hA
  set d := fun k => col' (gs A).1 k ⬝ᵥ col' (gs A).1 k with hdd
  have hs : ∀ k, √(d k) ≠ 0 := fun k => (Real.sqrt_pos.mpr (hd k)).ne'
  refine ⟨?_, ?_, ?_, fun i => ?_⟩
  · simp only [gsQR]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal]
    have : (fun k => (√(d k))⁻¹ * √(d k)) = fun _ => (1 : ℝ) := by
      funext k; exact inv_mul_cancel₀ (hs k)
    rw [this, diagonal_one, Matrix.one_mul]; exact h1
  · simp only [gsQR]
    rw [transpose_mul, diagonal_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc _ (gs A).1, h4,
      diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext k
    have hk : √(d k) * √(d k) = d k := Real.mul_self_sqrt (hd k).le
    change (√(d k))⁻¹ * (d k * (√(d k))⁻¹) = 1
    have : (√(d k))⁻¹ * (d k * (√(d k))⁻¹) = d k / (√(d k) * √(d k)) := by ring
    rw [this, hk, div_self (hd k).ne']
  · exact (blockTriangular_diagonal _).mul h2
  · simp only [gsQR, diagonal_mul, h3, mul_one]
    exact Real.sqrt_pos.mpr (hd i)

/-- Gram–Schmidt and Householder give the same positive QR (uniqueness). -/
theorem gsQR_eq_qrPos {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (h : n ≤ m)
    (hA : Function.Injective A.mulVec) : gsQR A = qrPos A h := by
  obtain ⟨a1, a2, a3, a4⟩ := gsQR_spec A hA
  obtain ⟨p1, p2, p3, p4⟩ := qrPos_spec A h hA
  obtain ⟨e1, e2⟩ := qr_unique a2 p2 a3 p3 a4 p4 (a1.symm.trans p1)
  exact Prod.ext e1 e2

end Libraries.numpy.QR
