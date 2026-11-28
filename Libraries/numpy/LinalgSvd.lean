import Mathlib
import Libraries.numpy.LinearAlgebra
import Libraries.numpy.SvdCore
import Libraries.numpy.LinalgQR
import Libraries.numpy.LinalgEigh

/-!
# `numpy.linalg.svd` / `svdvals`, `scipy.linalg.svd` / `svdvals`: twins

Defaults only: `full_matrices=True`, `compute_uv=True`. `u, s, vh = svd(a)` with `u` (`m × m`),
`s` (`min m n`, **descending**, `≥ 0`) and `vh` (`n × n`, right singular vectors as **rows**).
`svdvals(a)` is `s`.

* **Provable twins** (`ℝ`, noncomputable): `pyNumpySvdR`, `pyNumpySvdvalsR`, `pyScipySvdR`,
  `pyScipySvdvalsR`, all built on `Svd.svd`.
* **Runnable twins** (`Float`): one-sided (Hestenes) Jacobi on the columns of `a` (or of `aᵀ`
  when wide), sorted descending, `u` completed by Gram–Schmidt: `pyNumpySvd`, `pyNumpySvdvals`,
  `pyScipySvd`, `pyScipySvdvals`.
* **Exact certificate** on `ℚ` (`checkSvdQ`): `checkSvdQ_sound` shows a passing certificate's `s`
  *is* `svdvals(a)`.
-/

namespace Libraries.numpy

open Matrix Libraries.numpy.Svd Libraries.numpy.Eigh

abbrev svdRaggedMsg : String := "ValueError: svd() expects a rectangular matrix"

/-- The matrix the provable twins factor. -/
noncomputable def svdInput (B : List (List ℝ)) : Matrix (Fin B.length) (Fin (pyNumpyCols B)) ℝ :=
  listToMatR B.length (pyNumpyCols B) B

/-- `(u, s, vh)` for an `ℝ` list matrix. -/
noncomputable def svdReal (B : List (List ℝ)) : List (List ℝ) × List ℝ × List (List ℝ) :=
  if pyNumpyIsRectangular B then
    (matToListR (svd (svdInput B)).1,
     List.ofFn (fun j : Fin (min B.length (pyNumpyCols B)) => (svd (svdInput B)).2.1 j),
     matToListR (svd (svdInput B)).2.2ᵀ)
  else PastaLean.pyPanic svdRaggedMsg

noncomputable def pyNumpySvdR {α : Type} [PyNumpyRealScalar α] (A : List (List α)) :
    List (List ℝ) × List ℝ × List (List ℝ) :=
  svdReal (A.map (·.map PyNumpyRealScalar.toReal))
noncomputable def pyNumpySvdvalsR {α : Type} [PyNumpyRealScalar α] (A : List (List α)) : List ℝ :=
  (pyNumpySvdR A).2.1
/-- scipy's defaults (`full_matrices=True`) give the same factorisation. -/
noncomputable def pyScipySvdR {α : Type} [PyNumpyRealScalar α] (A : List (List α)) :
    List (List ℝ) × List ℝ × List (List ℝ) := pyNumpySvdR A
noncomputable def pyScipySvdvalsR {α : Type} [PyNumpyRealScalar α] (A : List (List α)) : List ℝ :=
  pyNumpySvdvalsR A

/-! ## Runnable twin (`Float`): one-sided Jacobi -/

/-- One-sided Jacobi on the columns `a` (`n` columns of length `m`, `m ≥ n`). Returns the
rotated columns (`A V`) and `V` (as columns). -/
def hestenes (a0 : Array (Array Float)) (m n : Nat) (sweeps : Nat := 80) :
    Array (Array Float) × Array (Array Float) := Id.run do
  let mut a := a0
  let mut v : Array (Array Float) :=
    (Array.range n).map fun c => (Array.range n).map fun r => if r == c then 1.0 else 0.0
  for _ in [0:sweeps] do
    let mut rotated := false
    for p in [0:n] do
      for q in [p+1:n] do
        let ap := a[p]!
        let aq := a[q]!
        let mut alpha := 0.0
        let mut beta := 0.0
        let mut gamma := 0.0
        for i in [0:m] do
          alpha := alpha + ap[i]! * ap[i]!
          beta := beta + aq[i]! * aq[i]!
          gamma := gamma + ap[i]! * aq[i]!
        if gamma != 0.0 && gamma.abs > 2.220446049250313e-16 * Float.sqrt (alpha * beta) then
          rotated := true
          let zeta := (beta - alpha) / (2.0 * gamma)
          let t := (if zeta < 0.0 then -1.0 else 1.0) / (zeta.abs + Float.sqrt (1.0 + zeta * zeta))
          let c := 1.0 / Float.sqrt (1.0 + t * t)
          let s := c * t
          a := a.set! p ((Array.range m).map fun i => c * ap[i]! - s * aq[i]!)
          a := a.set! q ((Array.range m).map fun i => s * ap[i]! + c * aq[i]!)
          let vp := v[p]!
          let vq := v[q]!
          v := v.set! p ((Array.range n).map fun i => c * vp[i]! - s * vq[i]!)
          v := v.set! q ((Array.range n).map fun i => s * vp[i]! + c * vq[i]!)
    if !rotated then break
  return (a, v)

def fdot (x y : Array Float) : Float := Id.run do
  let mut s := 0.0
  for i in [0:x.size] do s := s + x[i]! * y[i]!
  return s

/-- Complete orthonormal columns `us` (in `ℝᵐ`) to `m` columns: Gram–Schmidt (twice) on the
standard basis vector with the largest residual. -/
def completeBasis (us : Array (Array Float)) (m : Nat) : Array (Array Float) := Id.run do
  let mut out := us
  for _ in [us.size:m] do
    let mut best : Array Float := #[]
    let mut bestN := -1.0
    for k in [0:m] do
      let mut r : Array Float := (Array.range m).map fun i => if i == k then 1.0 else 0.0
      for _ in [0:2] do
        for u in out do
          let c := fdot u r
          r := (Array.range m).map fun i => r[i]! - c * u[i]!
      let nr := Float.sqrt (fdot r r)
      if nr > bestN then
        best := r
        bestN := nr
    out := out.push (best.map (· / bestN))
  return out

/-- Tall Float SVD (`m ≥ n`): `(U columns, s, V columns)`, `s` descending. -/
def svdTallFloat (cols : Array (Array Float)) (m n : Nat) :
    Array (Array Float) × Array Float × Array (Array Float) :=
  let (a, v) := hestenes cols m n
  let sig := a.map fun c => Float.sqrt (fdot c c)
  let order := (List.range n).mergeSort fun i j => sig[j]! ≤ sig[i]!
  let smax := sig.foldl max 0.0
  let tol := smax * (Float.ofNat (max m n)) * 2.220446049250313e-16
  let s := (order.map fun i => sig[i]!).toArray
  let vs := (order.map fun i => v[i]!).toArray
  let good := order.filter fun i => sig[i]! > tol
  let us := (good.map fun i => a[i]!.map (· / sig[i]!)).toArray
  -- columns for zero singular values come from the completion, after the nonzero ones
  (completeBasis us m, s, vs)

/-- Float `svd(a)` → `(u, s, vh)` (`full_matrices=True`). -/
def svdFloat (B : List (List Float)) : List (List Float) × List Float × List (List Float) :=
  let m := B.length
  let n := pyNumpyCols B
  let get (i j : Nat) : Float := (B.getD i []).getD j 0.0
  let rows (cs : Array (Array Float)) (len : Nat) : List (List Float) :=
    (List.range len).map fun r => (List.range cs.size).map fun c => (cs[c]!)[r]!
  if n ≤ m then
    let cols := (Array.range n).map fun j => (Array.range m).map fun i => get i j
    let (u, s, v) := svdTallFloat cols m n
    (rows u m, s.toList, v.toList.map (·.toList))
  else
    -- Aᵀ (n × m, tall) = U' Σ V'ᵀ  ⇒  A = V' Σᵀ U'ᵀ
    let cols := (Array.range m).map fun i => (Array.range n).map fun j => get i j
    let (u', s, v') := svdTallFloat cols n m
    (rows v' m, s.toList, u'.toList.map (·.toList))

def pyNumpySvd {α : Type} [PyNumpyScalar α] (A : List (List α)) :
    List (List Float) × List Float × List (List Float) :=
  let B := A.map (·.map toFloat)
  if pyNumpyIsRectangular B then svdFloat B else PastaLean.pyPanic svdRaggedMsg
def pyNumpySvdvals {α : Type} [PyNumpyScalar α] (A : List (List α)) : List Float := (pyNumpySvd A).2.1
def pyScipySvd {α : Type} [PyNumpyScalar α] (A : List (List α)) :
    List (List Float) × List Float × List (List Float) := pyNumpySvd A
def pyScipySvdvals {α : Type} [PyNumpyScalar α] (A : List (List α)) : List Float := pyNumpySvdvals A

/-! ## Exact certificate on `ℚ` -/

/-- `Σ` over `ℚ`. -/
def sigmaQ (m n : ℕ) (S : List ℚ) : Matrix (Fin m) (Fin n) ℚ :=
  Matrix.of fun i j => if (i : ℕ) = j then S.getD j 0 else 0

/-- Decide whether `(u, s, vh)` is an exact SVD of `a` in numpy's conventions. -/
def checkSvdQ (A U Vh : List (List ℚ)) (S : List ℚ) : Bool :=
  let m := A.length
  let n := pyNumpyCols A
  let Uq := listToMatR m m U
  let Vq := listToMatR n n Vh
  pyNumpyIsRectangular A && S.length == min m n &&
    decide (Uqᵀ * Uq = 1 ∧ Vq * Vqᵀ = 1 ∧ Uq * sigmaQ m n S * Vq = listToMatR m n A ∧
      (∀ j : Fin (min m n), 0 ≤ S.getD j 0) ∧
      ∀ i j : Fin (min m n), i ≤ j → S.getD j 0 ≤ S.getD i 0)

/-! ## Theorems -/

section Theorems

open Libraries.scipy

theorem svdReal_of_rect (B : List (List ℝ)) (h : pyNumpyIsRectangular B = true) :
    svdReal B = (matToListR (svd (svdInput B)).1,
     List.ofFn (fun j : Fin (min B.length (pyNumpyCols B)) => (svd (svdInput B)).2.1 j),
     matToListR (svd (svdInput B)).2.2ᵀ) := by
  simp [svdReal, h]

theorem pyNumpySvdR_real (A : List (List ℝ)) : pyNumpySvdR A = svdReal A := by
  unfold pyNumpySvdR; rw [map_toReal_id]

/-- Reading `s` back from the list gives the full `ℕ`-indexed sequence (zeros past `min m n`). -/
theorem getD_svals {m n : ℕ} {s : ℕ → ℝ} (htail : ∀ j, min m n ≤ j → s j = 0) :
    (fun j => (List.ofFn (fun j : Fin (min m n) => s j)).getD j 0) = s := by
  funext j
  by_cases hj : j < min m n
  · simp [List.getD_eq_getElem?_getD, hj]
  · rw [htail j (by omega)]; simp [List.getD_eq_getElem?_getD, show ¬ j < min m n from hj]

/-- **List-level `numpy.linalg.svd`** (`m, n ≥ 1`): `u, s, vh = svd(a)` satisfies
`u @ Σ @ vh == a` (with `Σ` the `m × n` matrix carrying `s` on its diagonal), `u.T @ u == I`,
`vh @ vh.T == I`, `len(s) == min(m, n)`, `s ≥ 0` and `s` descending. -/
theorem pyNumpySvdR_spec (A : List (List ℝ)) (hr : pyNumpyIsRectangular A = true)
    (hm : 0 < A.length) (hn : 0 < pyNumpyCols A) :
    let u := (pyNumpySvdR A).1
    let s := (pyNumpySvdR A).2.1
    let vh := (pyNumpySvdR A).2.2
    let S := matToListR (sigma A.length (pyNumpyCols A) fun j => s.getD j 0)
    pyNumpyMatmul (γ := ℝ) (pyNumpyMatmul (γ := ℝ) u S) vh = A ∧
    pyNumpyMatmul (γ := ℝ) (pyNumpyTranspose (γ := ℝ) u) u =
      matToListR (1 : Matrix (Fin A.length) (Fin A.length) ℝ) ∧
    pyNumpyMatmul (γ := ℝ) vh (pyNumpyTranspose (γ := ℝ) vh) =
      matToListR (1 : Matrix (Fin (pyNumpyCols A)) (Fin (pyNumpyCols A)) ℝ) ∧
    s.length = min A.length (pyNumpyCols A) ∧ (∀ x ∈ s, 0 ≤ x) ∧ s.SortedGE := by
  intro u s vh S
  have H := svd_isSVD (svdInput A)
  have hs : s = List.ofFn (fun j : Fin (min A.length (pyNumpyCols A)) =>
      (svd (svdInput A)).2.1 j) := by
    simp only [s, pyNumpySvdR_real, svdReal_of_rect A hr]
  have hu : u = matToListR (svd (svdInput A)).1 := by
    simp only [u, pyNumpySvdR_real, svdReal_of_rect A hr]
  have hv : vh = matToListR (svd (svdInput A)).2.2ᵀ := by
    simp only [vh, pyNumpySvdR_real, svdReal_of_rect A hr]
  have hS : S = matToListR (sigma A.length (pyNumpyCols A) (svd (svdInput A)).2.1) := by
    simp only [S, hs, getD_svals H.tail]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hu, hS, hv, matmul_matToListR cast_real_id hm hm, matmul_matToListR cast_real_id hm hn,
      ← H.decomp, svdInput, matToListR_listToMatR A _ (rect_rows A hr)]
  · rw [hu, transpose_matToListR cast_real_id hm, matmul_matToListR cast_real_id hm hm, H.orthU]
  · rw [hv, transpose_matToListR cast_real_id hn, matmul_matToListR cast_real_id hn hn,
      transpose_transpose, H.orthV]
  · simp [hs]
  · intro x hx
    rw [hs, List.mem_ofFn] at hx
    obtain ⟨j, rfl⟩ := hx
    exact H.nonneg _
  · rw [hs]
    apply Antitone.sortedGE_ofFn
    intro a b hab
    exact H.anti (by exact_mod_cast hab)

/-- **Singular values = √(eigenvalues of `aᵀa`), descending**: `s[j] = √(eigvalsh(a.T @ a)[n-1-j])`. -/
theorem pyNumpySvdvalsR_eig (A : List (List ℝ)) (hr : pyNumpyIsRectangular A = true)
    (j : Fin (min A.length (pyNumpyCols A))) :
    (pyNumpySvdvalsR A).getD j 0 = Real.sqrt (eighW ((svdInput A)ᵀ * svdInput A)
      (gram_isHermitian _) (Fin.rev (Fin.castLE (min_le_right _ _) j))) := by
  rw [← svd_s_eq]
  have := lt_min_iff.mp j.isLt
  simp [pyNumpySvdvalsR, pyNumpySvdR_real, svdReal_of_rect A hr, List.getD_eq_getElem?_getD, this]

/-- The squared singular values (padded with zeros to length `n`) are the roots of
`charpoly(aᵀa)`. -/
theorem pyNumpySvdvalsR_roots (A : List (List ℝ)) (hr : pyNumpyIsRectangular A = true) :
    ((svdInput A)ᵀ * svdInput A).charpoly.roots =
      ↑(List.ofFn fun j : Fin (pyNumpyCols A) => (pyNumpySvdvalsR A).getD j 0 ^ 2) := by
  have H := svd_isSVD (svdInput A)
  have e : (fun j => (pyNumpySvdvalsR A).getD j 0) = (svd (svdInput A)).2.1 := by
    simp only [pyNumpySvdvalsR, pyNumpySvdR_real, svdReal_of_rect A hr]
    exact getD_svals H.tail
  rw [H.gram_roots.1]
  congr 2
  funext j
  rw [← e]

/-- **Frobenius norm**: `sum(s**2) == sum(a**2)`. -/
theorem pyNumpySvdvalsR_frob (A : List (List ℝ)) (hr : pyNumpyIsRectangular A = true) :
    ∑ j : Fin (pyNumpyCols A), (pyNumpySvdvalsR A).getD j 0 ^ 2 =
      ∑ i, ∑ j, svdInput A i j ^ 2 := by
  have H := svd_isSVD (svdInput A)
  have e : (fun j => (pyNumpySvdvalsR A).getD j 0) = (svd (svdInput A)).2.1 := by
    simp only [pyNumpySvdvalsR, pyNumpySvdR_real, svdReal_of_rect A hr]
    exact getD_svals H.tail
  rw [← H.sum_sq, ← e]

/-- **Uniqueness**: any SVD of the input has the singular values numpy returns. -/
theorem pyNumpySvdvalsR_unique (A : List (List ℝ)) (hr : pyNumpyIsRectangular A = true)
    {U : Matrix (Fin A.length) (Fin A.length) ℝ} {s : ℕ → ℝ}
    {V : Matrix (Fin (pyNumpyCols A)) (Fin (pyNumpyCols A)) ℝ} (h : IsSVD (svdInput A) U s V) :
    pyNumpySvdvalsR A = List.ofFn (fun j : Fin (min A.length (pyNumpyCols A)) => s j) := by
  have := (svd_isSVD (svdInput A)).unique_s h
  simp only [pyNumpySvdvalsR, pyNumpySvdR_real, svdReal_of_rect A hr, this]

theorem pyScipySvdR_eq {α : Type} [PyNumpyRealScalar α] (A : List (List α)) :
    pyScipySvdR A = pyNumpySvdR A := rfl

theorem listToMatR_map {m n : ℕ} (A : List (List ℚ)) :
    listToMatR m n (A.map (·.map (fun q : ℚ => (q : ℝ)))) = (listToMatR m n A).map (Rat.castHom ℝ) := by
  ext i j
  simp only [listToMatR, of_apply, map_apply, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases h : A[(i : ℕ)]? <;> simp
  rename_i r
  cases r[(j : ℕ)]? <;> simp

theorem isRect_map {α β : Type} (f : α → β) (A : List (List α)) :
    pyNumpyIsRectangular (A.map (·.map f)) = pyNumpyIsRectangular A := by
  cases A with
  | nil => rfl
  | cons r rs => simp [pyNumpyIsRectangular, List.all_map, Function.comp_def]

theorem cols_map {α β : Type} (f : α → β) (A : List (List α)) :
    pyNumpyCols (A.map (·.map f)) = pyNumpyCols A := by
  cases A with
  | nil => rfl
  | cons r rs => simp [pyNumpyCols]

/-- **Soundness of the exact certificate.** If `checkSvdQ a u vh s` passes, then
`svdvals(a)` (the provable twin over `ℝ`) is exactly `s`. -/
theorem checkSvdQ_sound (A U Vh : List (List ℚ)) (S : List ℚ) (hc : checkSvdQ A U Vh S = true) :
    pyNumpySvdvalsR A = S.map (fun q : ℚ => (q : ℝ)) := by
  simp only [checkSvdQ, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  obtain ⟨⟨hr, hlen⟩, hUU, hVV, hdec, hnn, hanti⟩ := hc
  set B : List (List ℝ) := A.map (·.map PyNumpyRealScalar.toReal) with hB
  have hBl : B.length = A.length := by simp [hB]
  have hBc : pyNumpyCols B = pyNumpyCols A := cols_map _ A
  have hrB : pyNumpyIsRectangular B = true := by rw [hB, isRect_map]; exact hr
  set f := Rat.castHom ℝ
  set s : ℕ → ℝ := fun j => ((S.getD j 0 : ℚ) : ℝ) with hs
  have hsig : ∀ m n, (sigmaQ m n S).map f = sigma m n s := by
    intro m n; ext i j; simp only [sigmaQ, sigma, map_apply, of_apply]; split_ifs <;> simp [f, s]
  -- an SVD of the cast input, at sizes `A.length × cols A`
  have key : IsSVD ((listToMatR A.length (pyNumpyCols A) A).map f)
      ((listToMatR A.length A.length U).map f) s
      ((listToMatR (pyNumpyCols A) (pyNumpyCols A) Vh).map f)ᵀ := by
    have h1 := congrArg (fun X => X.map f) hdec
    simp only [Matrix.map_mul, hsig] at h1
    have h2 := congrArg (fun X => X.map f) hUU
    simp only [Matrix.map_mul, transpose_map, Matrix.map_one _ (map_zero _) (map_one _)] at h2
    have h3 := congrArg (fun X => X.map f) hVV
    simp only [Matrix.map_mul, transpose_map, Matrix.map_one _ (map_zero _) (map_one _)] at h3
    have htail : ∀ j, min A.length (pyNumpyCols A) ≤ j → s j = 0 := by
      intro j hj
      simp [s, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : S.length ≤ j)]
    have hnn' : ∀ j, 0 ≤ s j := by
      intro j
      by_cases hj : j < min A.length (pyNumpyCols A)
      · exact Rat.cast_nonneg.mpr (hnn ⟨j, hj⟩)
      · rw [htail j (by omega)]
    refine ⟨by rw [transpose_transpose]; exact h1.symm, h2, by rw [transpose_transpose]; exact h3,
      hnn', ?_, htail⟩
    intro a b hab
    by_cases hb : b < min A.length (pyNumpyCols A)
    · exact Rat.cast_le.mpr (hanti ⟨a, by omega⟩ ⟨b, hb⟩ hab)
    · rw [htail b (by omega)]; exact hnn' a
  -- transport to `svdInput B`
  have hin : svdInput B = (listToMatR B.length (pyNumpyCols B) A).map f := by
    show listToMatR B.length (pyNumpyCols B) (A.map (·.map (fun q : ℚ => (q : ℝ)))) = _
    rw [listToMatR_map]
  have key' : ∃ U' V', IsSVD (svdInput B) U' s V' := by
    rw [hin]
    revert key
    generalize hm : B.length = m
    generalize hn : pyNumpyCols B = n
    rw [hBl] at hm; rw [hBc] at hn
    subst hm hn
    intro key
    exact ⟨_, _, key⟩
  obtain ⟨U', V', hk⟩ := key'
  have : pyNumpySvdvalsR A = (svdReal B).2.1 := rfl
  rw [this, ← pyNumpySvdR_real]
  show pyNumpySvdvalsR B = _
  rw [pyNumpySvdvalsR_unique B hrB hk]
  apply List.ext_getElem (by simp [hBl, hBc, hlen])
  intro i h1 h2
  simp [s, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h2 : i < S.length)]

end Theorems

end Libraries.numpy
