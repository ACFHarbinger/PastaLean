import Mathlib
import Libraries.numpy.EighCore

/-!
# Singular value decomposition `svd` (provable twin)

For a real `m × n` matrix `A`:

* `sigma m n s`: the `m × n` "diagonal" matrix with `s j` at `(j, j)` (`s : ℕ → ℝ`, entries past
  `min m n` are never read).
* `IsSVD A U s V`: `A = U Σ Vᵀ`, `U` (`m × m`) and `V` (`n × n`) orthogonal, `s ≥ 0`, `s`
  descending (numpy's order), `s j = 0` for `j ≥ min m n`.
* `exists_svd` / `svd_isSVD`: every real matrix has one. Construction: `V` = eigenvectors of
  `AᵀA` in descending order (from `eighV`), `s = √eigenvalues`, `U` = the normalised columns of
  `A V` completed to an orthonormal basis (Gram–Schmidt, `gramSchmidtOrthonormalBasis`). Wide
  matrices go through `Aᵀ`.
* `IsSVD.sq_eq_eig`: `s j ² = eigh(AᵀA)` read in descending order; `IsSVD.gram_roots`: the
  multiset `{s j²}` is the root multiset of `charpoly (AᵀA)` (and of `AAᵀ`).
* `IsSVD.unique_s`: the singular values are unique.
* Vectors, honestly: `IsSVD.right_funcCalc` (any `f(AᵀA)` built from `V` is basis-independent, so
  the right singular subspaces are unique), `IsSVD.vec_unique_of_injective` (distinct `s j²`:
  each pair `(uⱼ, vⱼ)` is unique up to one common sign), `IsSVD.mulVec_col` (`A vⱼ = sⱼ uⱼ`).
* `IsSVD.dlt_last`: the last right-singular vector (last row of `Vh`) minimises `‖A h‖` over unit `h`.
-/

set_option linter.unusedSectionVars false

namespace Libraries.numpy.Svd

open Matrix Libraries.numpy.Eigh

variable {m n : ℕ}

/-- `Σ`: `s j` on the main diagonal of an `m × n` matrix. -/
def sigma (m n : ℕ) (s : ℕ → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => if (i : ℕ) = j then s j else 0

theorem sigma_transpose (s : ℕ → ℝ) : (sigma m n s)ᵀ = sigma n m s := by
  ext i j
  simp only [sigma, transpose_apply, of_apply]
  by_cases h : (j : ℕ) = i
  · simp [h]
  · simp [h, Ne.symm h]

theorem sigmaT_sigma (s : ℕ → ℝ) :
    (sigma m n s)ᵀ * sigma m n s = diagonal fun j : Fin n => if (j : ℕ) < m then s j ^ 2 else 0 := by
  ext j j'
  rw [Matrix.mul_apply, diagonal_apply]
  simp only [sigma, transpose_apply, of_apply]
  by_cases hj : (j : ℕ) < m
  · rw [Finset.sum_eq_single ⟨j, hj⟩]
    · by_cases hjj : j = j'
      · subst hjj; simp [hj, sq]
      · have : (j : ℕ) ≠ j' := fun e => hjj (Fin.ext e)
        simp [hjj, this]
    · intro i _ hi
      have : (i : ℕ) ≠ j := fun e => hi (Fin.ext e)
      simp [this]
    · simp
  · rw [Finset.sum_eq_zero]
    · simp [hj]
    · intro i _
      have : (i : ℕ) ≠ j := fun e => hj (e ▸ i.isLt)
      simp [this]

/-- A singular value decomposition, numpy conventions (`full_matrices=True`). -/
structure IsSVD (A : Matrix (Fin m) (Fin n) ℝ) (U : Matrix (Fin m) (Fin m) ℝ) (s : ℕ → ℝ)
    (V : Matrix (Fin n) (Fin n) ℝ) : Prop where
  decomp : A = U * sigma m n s * Vᵀ
  orthU : Uᵀ * U = 1
  orthV : Vᵀ * V = 1
  nonneg : ∀ j, 0 ≤ s j
  anti : Antitone s
  tail : ∀ j, min m n ≤ j → s j = 0

namespace IsSVD

variable {A : Matrix (Fin m) (Fin n) ℝ} {U : Matrix (Fin m) (Fin m) ℝ} {s : ℕ → ℝ}
  {V : Matrix (Fin n) (Fin n) ℝ}

/-- Transposing swaps the roles of `U` and `V`. -/
theorem transpose (h : IsSVD A U s V) : IsSVD Aᵀ V s U where
  decomp := by
    conv_lhs => rw [h.decomp]
    rw [transpose_mul, transpose_mul, transpose_transpose, sigma_transpose, Matrix.mul_assoc]
  orthU := h.orthV
  orthV := h.orthU
  nonneg := h.nonneg
  anti := h.anti
  tail := fun j hj => h.tail j (by rw [min_comm]; exact hj)

theorem mul_V (h : IsSVD A U s V) : A * V = U * sigma m n s := by
  rw [h.decomp, Matrix.mul_assoc, h.orthV, Matrix.mul_one]

/-- `A vⱼ = sⱼ uⱼ` for `i = j` (`j < min m n`). -/
theorem mulVec_col (h : IsSVD A U s V) (i : Fin m) (j : Fin n) (hij : (i : ℕ) = j) :
    A *ᵥ (fun l => V l j) = s j • fun l => U l i := by
  funext l
  have := congrFun (congrFun h.mul_V l) j
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single i] at this
  · simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
    rw [this]; simp [sigma, hij, mul_comm]
  · intro b _ hb
    have : (b : ℕ) ≠ j := fun e => hb (Fin.ext (e.trans hij.symm))
    simp [sigma, this]
  · simp

theorem sq_tail (h : IsSVD A U s V) (j : Fin n) :
    (if (j : ℕ) < m then s j ^ 2 else 0) = s j ^ 2 := by
  split_ifs with hj
  · rfl
  · rw [h.tail j (by omega)]; ring

/-- `AᵀA = V diag(s²) Vᵀ`. -/
theorem gram (h : IsSVD A U s V) :
    Aᵀ * A = V * diagonal (fun j : Fin n => s j ^ 2) * Vᵀ := by
  have e : (fun j : Fin n => if (j : ℕ) < m then s j ^ 2 else 0) = fun j : Fin n => s j ^ 2 :=
    funext h.sq_tail
  conv_lhs => rw [h.decomp]
  rw [transpose_mul, transpose_mul, transpose_transpose]
  calc V * ((sigma m n s)ᵀ * Uᵀ) * (U * sigma m n s * Vᵀ)
      = V * ((sigma m n s)ᵀ * (Uᵀ * U) * sigma m n s) * Vᵀ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [h.orthU, Matrix.mul_one, sigmaT_sigma, e]

/-- `AAᵀ = U diag(s²) Uᵀ`. -/
theorem gram' (h : IsSVD A U s V) :
    A * Aᵀ = U * diagonal (fun i : Fin m => s i ^ 2) * Uᵀ := by
  have := h.transpose.gram
  rwa [transpose_transpose] at this

theorem sq_anti (h : IsSVD A U s V) : Antitone fun j : Fin n => s j ^ 2 := by
  intro a b hab
  exact pow_le_pow_left₀ (h.nonneg _) (h.anti (by exact_mod_cast hab)) 2

/-- **Singular values = √(eigenvalues of `AᵀA`)**, read in descending order:
`s j ² = eigh(AᵀA)[0][n-1-j]`. -/
theorem sq_eq_eig (h : IsSVD A U s V) (j : Fin n) :
    s j ^ 2 = eighW (Aᵀ * A) (gram_isHermitian A) (Fin.rev j) := by
  set d : Fin n → ℝ := fun j => s j ^ 2
  have hmono : Monotone (d ∘ Fin.revPerm) := by
    intro a b hab
    exact h.sq_anti (Fin.rev_le_rev.mpr hab)
  have hdec : Aᵀ * A = V.submatrix id Fin.revPerm * diagonal (d ∘ Fin.revPerm) *
      (V.submatrix id Fin.revPerm)ᵀ := by
    rw [sort_preserves]; exact h.gram
  have := eigh_eigenvalues_unique _ (gram_isHermitian A) (submatrix_orth h.orthV _) hmono hdec
  have := congrFun this (Fin.rev j)
  simpa [d] using this

theorem sq_eq_eig' (h : IsSVD A U s V) (i : Fin m) :
    s i ^ 2 = eighW (A * Aᵀ) (by simpa using gram_isHermitian Aᵀ) (Fin.rev i) := by
  have := h.transpose.sq_eq_eig i
  simpa using this

/-- **Uniqueness of the singular values.** -/
theorem unique_s {U' : Matrix (Fin m) (Fin m) ℝ} {s' : ℕ → ℝ} {V' : Matrix (Fin n) (Fin n) ℝ}
    (h : IsSVD A U s V) (h' : IsSVD A U' s' V') : s = s' := by
  funext j
  by_cases hj : j < n
  · have e := (h.sq_eq_eig ⟨j, hj⟩).trans (h'.sq_eq_eig ⟨j, hj⟩).symm
    exact (sq_eq_sq₀ (h.nonneg j) (h'.nonneg j)).mp e
  · rw [h.tail j (by omega), h'.tail j (by omega)]

/-- **Frobenius norm**: `Σ s j² = Σ aᵢⱼ²`. -/
theorem sum_sq (h : IsSVD A U s V) : ∑ j : Fin n, s j ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  have e : (V * diagonal (fun j : Fin n => s j ^ 2) * Vᵀ).trace = ∑ j : Fin n, s j ^ 2 := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, h.orthV, Matrix.one_mul, trace_diagonal]
  rw [← e, ← h.gram]
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, transpose_apply, sq]
  exact Finset.sum_comm

/-- The `s j²` (`j < n`) are exactly the roots of `charpoly (AᵀA)`; the `s i²` (`i < m`) those of
`charpoly (AAᵀ)`. -/
theorem gram_roots (h : IsSVD A U s V) :
    (Aᵀ * A).charpoly.roots = ↑(List.ofFn fun j : Fin n => s j ^ 2) ∧
    (A * Aᵀ).charpoly.roots = ↑(List.ofFn fun i : Fin m => s i ^ 2) :=
  ⟨roots_of_decomp h.orthV h.gram, roots_of_decomp h.orthU h.gram'⟩

/-- **Right singular subspaces are unique**: for any `f`, `V diag(f ∘ s²) Vᵀ` is the same for every
SVD (it is `f(AᵀA)`). With `f` an indicator, these are the projections onto the right singular
subspaces. -/
theorem right_funcCalc {U' : Matrix (Fin m) (Fin m) ℝ} {V' : Matrix (Fin n) (Fin n) ℝ}
    (h : IsSVD A U s V) (h' : IsSVD A U' s V') (f : ℝ → ℝ) :
    V * diagonal (f ∘ fun j : Fin n => s j ^ 2) * Vᵀ =
      V' * diagonal (f ∘ fun j : Fin n => s j ^ 2) * V'ᵀ :=
  funcCalc_unique h.orthV h'.orthV (h.gram.symm.trans h'.gram) f

/-- Left singular subspaces likewise (`f(AAᵀ)`). -/
theorem left_funcCalc {U' : Matrix (Fin m) (Fin m) ℝ} {V' : Matrix (Fin n) (Fin n) ℝ}
    (h : IsSVD A U s V) (h' : IsSVD A U' s V') (f : ℝ → ℝ) :
    U * diagonal (f ∘ fun i : Fin m => s i ^ 2) * Uᵀ =
      U' * diagonal (f ∘ fun i : Fin m => s i ^ 2) * U'ᵀ :=
  funcCalc_unique h.orthU h'.orthU (h.gram'.symm.trans h'.gram') f

/-- **Distinct singular values**: each right singular vector is unique up to sign, and when
`sⱼ > 0` the matching left singular vector carries the same sign (`uⱼ = A vⱼ / sⱼ`). -/
theorem vec_unique_of_injective {U' : Matrix (Fin m) (Fin m) ℝ} {V' : Matrix (Fin n) (Fin n) ℝ}
    (h : IsSVD A U s V) (h' : IsSVD A U' s V')
    (hinj : Function.Injective fun j : Fin n => s j ^ 2) (i : Fin m) (j : Fin n)
    (hij : (i : ℕ) = j) (hs : s j ≠ 0) :
    ((fun l => V' l j) = (fun l => V l j) ∧ (fun l => U' l i) = fun l => U l i) ∨
    ((fun l => V' l j) = (fun l => -V l j) ∧ (fun l => U' l i) = fun l => -U l i) := by
  have hu : ∀ {W : Matrix (Fin m) (Fin m) ℝ} {X : Matrix (Fin n) (Fin n) ℝ}, IsSVD A W s X →
      (fun l => W l i) = (s j)⁻¹ • (A *ᵥ fun l => X l j) := by
    intro W X hW
    rw [hW.mulVec_col i j hij, smul_smul, inv_mul_cancel₀ hs, one_smul]
  rcases eigvec_unique_of_injective hinj h.orthV h'.orthV (h.gram.symm.trans h'.gram) j with e | e
  · left; refine ⟨e, ?_⟩; rw [hu h', hu h, e]
  · right; refine ⟨e, ?_⟩
    have e2 : (fun l => -U l i) = -(fun l => U l i) := rfl
    have e3 : (fun l => -V l j) = -(fun l => V l j) := rfl
    rw [e2, hu h', hu h, e, e3, mulVec_neg, smul_neg]

/-- `xᵀ (V diag d Vᵀ) x = Σ dᵢ yᵢ²` and `xᵀx = Σ yᵢ²` with `y = Vᵀx`, for orthogonal `V`. -/
theorem quad_orth {k : ℕ} {W : Matrix (Fin k) (Fin k) ℝ} (hW : W * Wᵀ = 1) (d : Fin k → ℝ)
    (x : Fin k → ℝ) :
    x ⬝ᵥ ((W * diagonal d * Wᵀ) *ᵥ x) = ∑ i, d i * (Wᵀ *ᵥ x) i ^ 2 ∧
    x ⬝ᵥ x = ∑ i, (Wᵀ *ᵥ x) i ^ 2 := by
  set y := Wᵀ *ᵥ x with hy
  have hx : x = W *ᵥ y := by rw [hy, mulVec_mulVec, hW, one_mulVec]
  have key : ∀ z, x ⬝ᵥ (W *ᵥ z) = y ⬝ᵥ z := by
    intro z; rw [dotProduct_mulVec, ← mulVec_transpose]
  constructor
  · rw [← mulVec_mulVec, ← mulVec_mulVec, key]
    simp [dotProduct, mulVec_diagonal, sq]; apply Finset.sum_congr rfl; intro i _; ring
  · conv_lhs => arg 2; rw [hx]
    rw [key]
    simp [dotProduct, sq]

/-- **DLT via SVD.** The last right-singular vector `v = Vh[-1]` is a unit vector, `‖A v‖² = s_last²`,
and it minimises `‖A h‖` over unit `h`. -/
theorem dlt_last {k : ℕ} {A : Matrix (Fin m) (Fin (k + 1)) ℝ} {U : Matrix (Fin m) (Fin m) ℝ}
    {V : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} (h : IsSVD A U s V) :
    let v := fun l => V l (Fin.last k)
    v ⬝ᵥ v = 1 ∧ (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = s k ^ 2 ∧
    ∀ x, x ⬝ᵥ x = 1 → (A *ᵥ v) ⬝ᵥ (A *ᵥ v) ≤ (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
  intro v
  have hVV := orth_comm h.orthV
  have hv1 : v ⬝ᵥ v = 1 := by
    have := congrFun (congrFun h.orthV (Fin.last k)) (Fin.last k)
    simpa [Matrix.mul_apply, dotProduct, v] using this
  have hVv : Vᵀ *ᵥ v = Pi.single (Fin.last k) 1 := by
    funext i
    have := congrFun (congrFun h.orthV i) (Fin.last k)
    simp only [Matrix.mul_apply, transpose_apply, Matrix.one_apply] at this
    simp only [mulVec, dotProduct, transpose_apply, v, Pi.single_apply]
    rw [this]
  have hval : (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = s k ^ 2 := by
    rw [norm_sq_mulVec, h.gram, (quad_orth hVV _ v).1, hVv]
    rw [Finset.sum_eq_single (Fin.last k)]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  refine ⟨hv1, hval, fun x hx => ?_⟩
  rw [hval, norm_sq_mulVec, h.gram]
  obtain ⟨e1, e2⟩ := quad_orth hVV (fun j : Fin (k + 1) => s j ^ 2) x
  rw [e1]
  have : s k ^ 2 = s k ^ 2 * ∑ i, (Vᵀ *ᵥ x) i ^ 2 := by rw [← e2, hx, mul_one]
  rw [this, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact pow_le_pow_left₀ (h.nonneg _) (h.anti (by have := i.isLt; simp; omega)) 2

end IsSVD

/-! ## Existence -/

/-- Complete pairwise-orthogonal columns `c j ∈ ℝᵐ` (`n ≤ m`) to an orthogonal `U` whose column
`j` is `c j / ‖c j‖` whenever `c j ≠ 0`. -/
theorem complete_orth (hnm : n ≤ m) (c : Fin n → Fin m → ℝ)
    (hc : ∀ j j', j ≠ j' → c j ⬝ᵥ c j' = 0) :
    ∃ U : Matrix (Fin m) (Fin m) ℝ, Uᵀ * U = 1 ∧
      ∀ j : Fin n, ∀ i, Real.sqrt (c j ⬝ᵥ c j) * U i (Fin.castLE hnm j) = c j i := by
  classical
  let f : Fin m → EuclideanSpace ℝ (Fin m) := fun i =>
    if h : (i : ℕ) < n then WithLp.toLp 2 (c ⟨i, h⟩) else 0
  have inner_toLp : ∀ x y : Fin m → ℝ,
      inner ℝ (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin m)) (WithLp.toLp 2 y) = y ⬝ᵥ x := by
    intro x y; simp [PiLp.inner_apply, dotProduct]
  have hf : Pairwise fun i j => inner ℝ (f i) (f j) = 0 := by
    intro i j hij
    simp only [f]
    split_ifs with h1 h2
    · rw [inner_toLp]; apply hc
      intro e; apply hij; ext; simpa using (congrArg Fin.val e).symm
    · simp
    · simp
    · simp
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = Fintype.card (Fin m) := by simp
  let b := InnerProductSpace.gramSchmidtOrthonormalBasis hcard f
  refine ⟨Matrix.of fun i j => b j i, ?_, ?_⟩
  · ext j j'
    have := (orthonormal_iff_ite.mp b.orthonormal) j' j
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at this
    simp only [Matrix.mul_apply, transpose_apply, of_apply, Matrix.one_apply]
    rw [this]
    by_cases h : j = j' <;> simp [h, eq_comm]
  · intro j i
    by_cases h0 : c j = 0
    · simp [h0]
    have hfj : f (Fin.castLE hnm j) = WithLp.toLp 2 (c j) := by
      simp [f]
    have hne : f (Fin.castLE hnm j) ≠ 0 := by
      rw [hfj]; intro e; apply h0; simpa using congrArg WithLp.ofLp e
    have hb := InnerProductSpace.gramSchmidtOrthonormalBasis_apply_of_orthogonal hcard hf hne
    have hnorm : ‖(WithLp.toLp 2 (c j) : EuclideanSpace ℝ (Fin m))‖ = Real.sqrt (c j ⬝ᵥ c j) := by
      rw [EuclideanSpace.norm_eq]; simp [dotProduct, sq]
    have hpos : Real.sqrt (c j ⬝ᵥ c j) ≠ 0 := by
      rw [← hnorm]; intro e; apply h0; simpa using e
    simp only [of_apply]
    show Real.sqrt (c j ⬝ᵥ c j) * (b (Fin.castLE hnm j)) i = c j i
    rw [hb, hfj, hnorm]
    simp [hpos]

/-- Tall case (`n ≤ m`). -/
theorem exists_svd_tall (A : Matrix (Fin m) (Fin n) ℝ) (hnm : n ≤ m) :
    ∃ U s V, IsSVD A U s V := by
  set G := Aᵀ * A
  have hG : G.IsHermitian := gram_isHermitian A
  set V := (eighV G hG).submatrix id Fin.revPerm with hVdef
  set d : Fin n → ℝ := fun j => eighW G hG (Fin.rev j) with hd
  have hV : Vᵀ * V = 1 := submatrix_orth (eighV_orth G hG) _
  have hGV : G * V = V * diagonal d := by
    have := (eigh_spec G hG).2.2.2.1
    ext i j
    rw [mul_diagonal]
    have e := congrFun (congrFun this i) (Fin.revPerm j)
    rw [mul_diagonal] at e
    calc (G * V) i j = (G * eighV G hG) i (Fin.revPerm j) := by simp [V, Matrix.mul_apply]
      _ = _ := by rw [e]; simp [V, d]
  set c : Fin n → Fin m → ℝ := fun j i => (A * V) i j with hc
  have hcc : ∀ j j', c j ⬝ᵥ c j' = diagonal d j j' := by
    intro j j'
    have : (A * V)ᵀ * (A * V) = diagonal d := by
      rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ, hGV, ← Matrix.mul_assoc, hV,
        Matrix.one_mul]
    rw [← this, Matrix.mul_apply]
    simp [c, dotProduct]
  have hd0 : ∀ j, 0 ≤ d j := by
    intro j
    have := hcc j j
    rw [diagonal_apply_eq] at this
    rw [← this]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  obtain ⟨U, hU, hUc⟩ := complete_orth hnm c (fun j j' hjj => by rw [hcc, diagonal_apply_ne _ hjj])
  set s : ℕ → ℝ := fun k => if hk : k < n then Real.sqrt (d ⟨k, hk⟩) else 0 with hs
  have hdanti : Antitone d := by
    intro a b hab
    exact eighW_monotone G hG (Fin.rev_le_rev.mpr hab)
  refine ⟨U, s, V, ?_, hU, hV, ?_, ?_, ?_⟩
  · have hAV : A * V = U * sigma m n s := by
      ext i j
      symm
      rw [show (U * sigma m n s) i j = ∑ l, U i l * sigma m n s l j from rfl,
        Finset.sum_eq_single (Fin.castLE hnm j)]
      · have := hUc j i
        rw [hcc, diagonal_apply_eq] at this
        simp only [sigma, of_apply, Fin.val_castLE, ite_true]
        rw [show s j = Real.sqrt (d j) by simp [s]]
        rw [mul_comm, this]
      · intro b _ hb
        have : (b : ℕ) ≠ j := fun e => hb (Fin.ext (by simpa using e))
        simp [sigma, this]
      · simp
    calc A = A * V * Vᵀ := by rw [Matrix.mul_assoc, orth_comm hV, Matrix.mul_one]
      _ = _ := by rw [hAV]
  · intro j; simp only [s]; split_ifs <;> simp [Real.sqrt_nonneg]
  · intro a b hab
    simp only [s]
    split_ifs with hb ha ha
    · exact Real.sqrt_le_sqrt (hdanti (show (⟨a, ha⟩ : Fin n) ≤ ⟨b, hb⟩ from hab))
    · omega
    · exact Real.sqrt_nonneg _
    · rfl
  · intro j hj
    have : n ≤ j := by rw [min_eq_right hnm] at hj; exact hj
    simp [s, show ¬ j < n by omega]

/-- **Every real matrix has an SVD** (numpy conventions). -/
theorem exists_svd (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ p : Matrix (Fin m) (Fin m) ℝ × (ℕ → ℝ) × Matrix (Fin n) (Fin n) ℝ,
      IsSVD A p.1 p.2.1 p.2.2 := by
  by_cases h : n ≤ m
  · obtain ⟨U, s, V, hs⟩ := exists_svd_tall A h
    exact ⟨(U, s, V), hs⟩
  · obtain ⟨U, s, V, hs⟩ := exists_svd_tall Aᵀ (by omega)
    have := hs.transpose
    rw [transpose_transpose] at this
    exact ⟨(V, s, U), this⟩

/-- The chosen SVD `(U, s, V)`; numpy returns `(U, s[:min m n], Vᵀ)`. -/
noncomputable def svd (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin m) ℝ × (ℕ → ℝ) × Matrix (Fin n) (Fin n) ℝ :=
  (exists_svd A).choose

theorem svd_isSVD (A : Matrix (Fin m) (Fin n) ℝ) :
    IsSVD A (svd A).1 (svd A).2.1 (svd A).2.2 :=
  (exists_svd A).choose_spec

/-- The singular values in closed form: `s j = √(eigh(AᵀA)[0][n-1-j])`. -/
theorem svd_s_eq (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    (svd A).2.1 j = Real.sqrt (eighW (Aᵀ * A) (gram_isHermitian A) (Fin.rev j)) := by
  rw [← (svd_isSVD A).sq_eq_eig j, Real.sqrt_sq ((svd_isSVD A).nonneg _)]

end Libraries.numpy.Svd
