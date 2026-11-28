import Mathlib
import Libraries.numpy.LinearAlgebra
import Libraries.numpy.QRCore
import Libraries.numpy.LinalgCholesky

/-!
# `numpy.linalg.qr` / `scipy.linalg.qr`: twins

* **Provable twins** over `ℝ` (inputs `ℚ`/`ℝ`/ints are cast to `ℝ`):
  * `pyNumpyQrR`: `numpy.linalg.qr(a)` with the default `mode='reduced'`, i.e. `Q` is `m × k`
    and `R` is `k × n` with `k = min m n`.
  * `pyScipyQrR`: `scipy.linalg.qr(a)` with the default `mode='full'`, i.e. `Q` is `m × m`
    and `R` is `m × n`.

  Both run the verified Householder recursion `Libraries.numpy.QR.hhAux`, which uses LAPACK's
  `dlarfg` sign convention, so the signs match numpy and scipy, not the "positive diagonal" QR.
* **Exact square-root-free twin** `pyGsField` (any ordered field, `#eval` on `ℚ`):
  unnormalised Gram–Schmidt `A = Q' R'`, with `R'` unit upper-triangular and the columns
  of `Q'` orthogonal.
* **Runnable twins** (`Float`) `pyNumpyQr` / `pyScipyQr`: LAPACK `dgeqr2` (Householder,
  `dlarfg`/`dlarf`) followed by `dorg2r`, which builds `Q` in the same operation order as
  LAPACK.
-/

namespace Libraries.numpy

open Matrix Libraries.numpy.QR

/-! ## Rectangular list ↔ matrix bridge -/

/-- Read a list of rows as an `m × n` matrix (missing entries read as `0`). -/
def listToMatR {K : Type*} [Zero K] (m n : ℕ) (A : List (List K)) : Matrix (Fin m) (Fin n) K :=
  Matrix.of fun i j => (A.getD i []).getD j 0

/-- Write an `m × n` matrix as a list of rows. -/
def matToListR {K : Type*} {m n : ℕ} (M : Matrix (Fin m) (Fin n) K) : List (List K) :=
  List.ofFn fun i => List.ofFn (M i)

/-- Message for a ragged (non-rectangular) input. -/
abbrev qrRaggedMsg : String := "ValueError: qr() expects a rectangular matrix"

/-! ## Provable twins (`ℝ`) -/

/-- `numpy.linalg.qr(a)` (`mode='reduced'`), provable twin. For `m ≥ n` it returns the thin
factors (`m × n`, `n × n`); for `m < n`, numpy's reduced QR is the full one. -/
noncomputable def pyNumpyQrR {α : Type} [PyNumpyRealScalar α] (A : List (List α)) :
    List (List ℝ) × List (List ℝ) :=
  let B := A.map (·.map PyNumpyRealScalar.toReal)
  if pyNumpyIsRectangular B then
    let M := listToMatR B.length (pyNumpyCols B) B
    if h : pyNumpyCols B ≤ B.length then
      (matToListR (qrThin M h).1, matToListR (qrThin M h).2)
    else (matToListR (qrFull M).1, matToListR (qrFull M).2)
  else PastaLean.pyPanic qrRaggedMsg

/-- `scipy.linalg.qr(a)` (`mode='full'`), provable twin: `Q` is `m × m`, `R` is `m × n`. -/
noncomputable def pyScipyQrR {α : Type} [PyNumpyRealScalar α] (A : List (List α)) :
    List (List ℝ) × List (List ℝ) :=
  let B := A.map (·.map PyNumpyRealScalar.toReal)
  if pyNumpyIsRectangular B then
    let M := listToMatR B.length (pyNumpyCols B) B
    (matToListR (qrFull M).1, matToListR (qrFull M).2)
  else PastaLean.pyPanic qrRaggedMsg

/-- Exact unnormalised Gram–Schmidt `(Q', R')`. Computable on `ℚ`. -/
def pyGsField {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Inhabited K]
    (A : List (List K)) : List (List K) × List (List K) :=
  if pyNumpyIsRectangular A then
    let r := gs (listToMatR A.length (pyNumpyCols A) A)
    (matToListR r.1, matToListR r.2)
  else PastaLean.pyPanic qrRaggedMsg

/-! ## Runnable twin (`Float`): LAPACK `dgeqr2` + `dorg2r` -/

/-- LAPACK `dlapy2`: `√(x² + y²)` without overflow. -/
def lapy2 (x y : Float) : Float :=
  let xa := x.abs
  let ya := y.abs
  let w := if xa < ya then ya else xa
  let z := if xa < ya then xa else ya
  if z == 0.0 then w else w * Float.sqrt (1.0 + (z / w) * (z / w))

/-- `dgeqr2` on an `m × n` array: returns the packed result (`R` on and above the diagonal,
Householder vectors below, with an implicit `1` on the diagonal) and the `τ`s. -/
def geqr2 (A : Array (Array Float)) (m n : Nat) : Array (Array Float) × Array Float := Id.run do
  let k := min m n
  let mut a := A
  let mut taus : Array Float := Array.replicate k 0.0
  for i in [0:k] do
    let alpha := (a[i]!)[i]!
    let mut ss := 0.0
    for r in [i+1:m] do
      ss := ss + (a[r]!)[i]! * (a[r]!)[i]!
    let xnorm := Float.sqrt ss
    if xnorm != 0.0 then
      -- dlarfg: β = -sign(α) ‖x‖, τ = (β - α)/β, v = x / (α - β)
      let nrm := lapy2 alpha xnorm
      let beta := if alpha < 0.0 then nrm else -nrm
      let tau := (beta - alpha) / beta
      let scal := 1.0 / (alpha - beta)
      for r in [i+1:m] do
        a := a.modify r fun row => row.set! i (row[i]! * scal)
      a := a.modify i fun row => row.set! i beta
      taus := taus.set! i tau
      -- dlarf (left): w = Cᵀ v, C := C - τ v wᵀ on rows i.., columns i+1..
      for j in [i+1:n] do
        let mut w := (a[i]!)[j]!
        for r in [i+1:m] do
          w := w + (a[r]!)[j]! * (a[r]!)[i]!
        let t := -tau * w
        a := a.modify i fun row => row.set! j (row[j]! + t)
        for r in [i+1:m] do
          let vr := (a[r]!)[i]!
          a := a.modify r fun row => row.set! j (row[j]! + vr * t)
  return (a, taus)

/-- `dorg2r`: form the first `nq` columns of `Q = H₀ H₁ ⋯ H_{k-1}` from the packed
reflectors. -/
def org2r (packed : Array (Array Float)) (taus : Array Float) (m nq k : Nat) :
    Array (Array Float) := Id.run do
  -- columns `< k` hold the reflectors; the others start as unit vectors
  let mut q : Array (Array Float) := (Array.range m).map fun r => (Array.range nq).map fun c =>
    if c < k then (if r > c then (packed[r]!)[c]! else 0.0) else (if r == c then 1.0 else 0.0)
  for ii in [0:k] do
    let i := k - 1 - ii
    let tau := taus[i]!
    if i + 1 < nq then
      q := q.modify i fun row => row.set! i 1.0
      if tau != 0.0 then
        for j in [i+1:nq] do
          let mut w := (q[i]!)[j]!
          for r in [i+1:m] do
            w := w + (q[r]!)[j]! * (q[r]!)[i]!
          let t := -tau * w
          q := q.modify i fun row => row.set! j (row[j]! + t)
          for r in [i+1:m] do
            let vr := (q[r]!)[i]!
            q := q.modify r fun row => row.set! j (row[j]! + vr * t)
    for r in [i+1:m] do
      q := q.modify r fun row => row.set! i (-tau * row[i]!)
    q := q.modify i fun row => row.set! i (1.0 - tau)
    for r in [0:i] do
      q := q.modify r fun row => row.set! i 0.0
  return q

/-- Upper-triangular part of the first `rows` rows of the packed factor. -/
def packedR (packed : Array (Array Float)) (rows n : Nat) : List (List Float) :=
  (List.range rows).map fun r => (List.range n).map fun c => if c < r then 0.0 else (packed[r]!)[c]!

/-- Float Householder QR. `full = true` for scipy's `mode='full'`; else numpy's `'reduced'`. -/
def qrFloat (B : List (List Float)) (full : Bool) : List (List Float) × List (List Float) :=
  let m := B.length
  let n := pyNumpyCols B
  let k := min m n
  let (packed, taus) := geqr2 (B.toArray.map List.toArray) m n
  let nq := if full then m else k
  let Q := org2r packed taus m nq k
  (Q.toList.map Array.toList, packedR packed (if full then m else k) n)

/-- `numpy.linalg.qr(a)` (`mode='reduced'`), runnable twin. -/
def pyNumpyQr {α : Type} [PyNumpyScalar α] (A : List (List α)) :
    List (List Float) × List (List Float) :=
  let B := A.map (·.map toFloat)
  if pyNumpyIsRectangular B then qrFloat B false else PastaLean.pyPanic qrRaggedMsg

/-- `scipy.linalg.qr(a)` (`mode='full'`), runnable twin. -/
def pyScipyQr {α : Type} [PyNumpyScalar α] (A : List (List α)) :
    List (List Float) × List (List Float) :=
  let B := A.map (·.map toFloat)
  if pyNumpyIsRectangular B then qrFloat B true else PastaLean.pyPanic qrRaggedMsg


/-! ## List-level theorems -/

section Theorems

open Libraries.scipy

theorem matToListR_length {K : Type*} {m n : ℕ} (M : Matrix (Fin m) (Fin n) K) :
    (matToListR M).length = m := by simp [matToListR]

theorem matToListR_rect {K : Type*} {m n : ℕ} (M : Matrix (Fin m) (Fin n) K) :
    ∀ row ∈ matToListR M, row.length = n := by
  intro row h
  simp only [matToListR, List.mem_ofFn] at h
  obtain ⟨i, rfl⟩ := h
  simp

theorem matToListR_ne_nil {K : Type*} {m n : ℕ} (hm : 0 < m) (M : Matrix (Fin m) (Fin n) K) :
    matToListR M ≠ [] := by
  intro h; have := matToListR_length M; rw [h] at this; simp at this; omega

variable {K : Type} [Field K] [Inhabited K] [PyNumpyCompute K K]

/-- `pyNumpyMatmul` on matrix lists is Mathlib's product (`m, k > 0`; the entry cast is `id`). -/
theorem matmul_matToListR (hc : (PyNumpyCompute.cast : K → K) = id) {m k n : ℕ}
    (hm : 0 < m) (hk : 0 < k) (M : Matrix (Fin m) (Fin k) K) (N : Matrix (Fin k) (Fin n) K) :
    pyNumpyMatmul (γ := K) (matToListR M) (matToListR N) = matToListR (M * N) := by
  unfold pyNumpyMatmul
  rw [isRectangular_of _ k (matToListR_rect M), isRectangular_of _ n (matToListR_rect N),
    cols_of _ k (matToListR_ne_nil hm M) (matToListR_rect M),
    cols_of _ n (matToListR_ne_nil hk N) (matToListR_rect N)]
  simp only [pyNumpyRows, matToListR_length, Bool.and_self, decide_true, ite_true]
  have hcast : (PyNumpyJoin.castL (α := K) (β := K) : K → K) = id := hc
  have hcastR : (PyNumpyJoin.castR (α := K) (β := K) : K → K) = id := hc
  have hidM : List.map (List.map (id : K → K)) (matToListR M) = matToListR M := by simp
  have hidN : List.map (List.map (id : K → K)) (matToListR N) = matToListR N := by simp
  simp only [hcast, hcastR]
  rw [hidM, hidN]
  have hT : ((List.range n).map fun c => (matToListR N).map fun row => row.getD c 0) =
      List.ofFn fun j => List.ofFn fun l => N l j := by
    apply List.ext_getElem (by simp)
    intro c h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    apply List.ext_getElem (by simp [matToListR])
    intro l h3 h4
    simp [matToListR, List.getD_eq_getElem?_getD]
    simp at h2 h4
    simp [h2]
  rw [hT]
  apply List.ext_getElem (by simp [matToListR])
  intro i h1 h2
  simp only [matToListR, List.getElem_map, List.getElem_ofFn] at *
  apply List.ext_getElem (by simp)
  intro j h3 h4
  simp only [List.getElem_map, List.getElem_ofFn]
  rw [dotField_ofFn, Matrix.mul_apply]

/-- `np.transpose` on matrix lists is Mathlib's transpose (`m > 0`). -/
theorem transpose_matToListR (hc : (PyNumpyCompute.cast : K → K) = id) {m n : ℕ} (hm : 0 < m)
    (M : Matrix (Fin m) (Fin n) K) :
    pyNumpyTranspose (γ := K) (matToListR M) = matToListR Mᵀ := by
  unfold pyNumpyTranspose
  rw [isRectangular_of _ n (matToListR_rect M)]
  simp only [ite_true]
  rw [cols_of _ n (matToListR_ne_nil hm M) (matToListR_rect M)]
  have hid : pyNumpyArrayOver (γ := K) (matToListR M) = matToListR M := by
    simp [pyNumpyArrayOver, hc]
  rw [hid]
  apply List.ext_getElem (by simp [matToListR])
  intro c h1 h2
  simp only [List.getElem_map, List.getElem_range, matToListR, List.getElem_ofFn]
  apply List.ext_getElem (by simp)
  intro l h3 h4
  simp at h1 h4
  simp [List.getD_eq_getElem?_getD, h1]

/-- A rectangular list matrix round-trips through `listToMatR`. -/
theorem matToListR_listToMatR {L : Type*} [Zero L] (A : List (List L)) (n : ℕ)
    (h : ∀ row ∈ A, row.length = n) : matToListR (listToMatR A.length n A) = A := by
  apply List.ext_getElem (by simp [matToListR])
  intro i h1 h2
  simp only [matToListR, List.getElem_ofFn, listToMatR]
  have hrow := h A[i] (List.getElem_mem _)
  apply List.ext_getElem (by simp [hrow])
  intro j h3 h4
  simp [List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by omega)]
  simp

theorem rect_rows {L : Type*} (A : List (List L)) (h : pyNumpyIsRectangular A = true) :
    ∀ row ∈ A, row.length = pyNumpyCols A := by
  cases A with
  | nil => simp
  | cons r rs =>
    simp only [pyNumpyIsRectangular, List.all_eq_true, decide_eq_true_eq] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rfl
    · exact h x hx

end Theorems

section RealTheorems

open Libraries.scipy

theorem cast_real_id : (PyNumpyCompute.cast : ℝ → ℝ) = id := rfl
theorem cast_rat_id : (PyNumpyCompute.cast : ℚ → ℚ) = id := rfl

/-- The matrix the provable QR twins factor, for `ℝ` input. -/
noncomputable def qrInput (A : List (List ℝ)) : Matrix (Fin A.length) (Fin (pyNumpyCols A)) ℝ :=
  listToMatR A.length (pyNumpyCols A) A

theorem pyNumpyQrR_thin (A : List (List ℝ)) (hr : pyNumpyIsRectangular A = true)
    (h : pyNumpyCols A ≤ A.length) :
    pyNumpyQrR A = (matToListR (qrThin (qrInput A) h).1, matToListR (qrThin (qrInput A) h).2) := by
  unfold pyNumpyQrR
  rw [map_toReal_id]
  simp [hr, h, qrInput]

theorem pyScipyQrR_eq (A : List (List ℝ)) (hr : pyNumpyIsRectangular A = true) :
    pyScipyQrR A = (matToListR (qrFull (qrInput A)).1, matToListR (qrFull (qrInput A)).2) := by
  unfold pyScipyQrR
  rw [map_toReal_id]
  simp only [hr, ite_true, qrInput]

/-- For a wide input (`m < n`) numpy's reduced QR **is** scipy's full QR. -/
theorem pyNumpyQrR_wide (A : List (List ℝ)) (hr : pyNumpyIsRectangular A = true)
    (h : A.length < pyNumpyCols A) : pyNumpyQrR A = pyScipyQrR A := by
  unfold pyNumpyQrR pyScipyQrR
  rw [map_toReal_id]
  simp [hr, not_le.mpr h]

/-- **List-level `numpy.linalg.qr`** (`m ≥ n ≥ 1`, any rank): `q, r = qr(a)` satisfies
`q @ r == a`, `q.T @ q == I` and `r` is upper-triangular, with numpy's own `matmul`/`transpose`. -/
theorem pyNumpyQrR_spec (A : List (List ℝ)) (hr : pyNumpyIsRectangular A = true)
    (hn : 0 < pyNumpyCols A) (h : pyNumpyCols A ≤ A.length) :
    pyNumpyMatmul (γ := ℝ) (pyNumpyQrR A).1 (pyNumpyQrR A).2 = A ∧
    pyNumpyMatmul (γ := ℝ) (pyNumpyTranspose (γ := ℝ) (pyNumpyQrR A).1) (pyNumpyQrR A).1 =
      matToListR (1 : Matrix (Fin (pyNumpyCols A)) (Fin (pyNumpyCols A)) ℝ) ∧
    ∀ i j : Fin (pyNumpyCols A), j < i → (((pyNumpyQrR A).2.getD i []).getD j 0 = 0) := by
  have hm : 0 < A.length := lt_of_lt_of_le hn h
  obtain ⟨h1, h2, h3⟩ := qrThin_spec (qrInput A) h
  rw [pyNumpyQrR_thin A hr h]
  refine ⟨?_, ?_, fun i j hij => ?_⟩
  · rw [matmul_matToListR cast_real_id hm hn, ← h1, qrInput,
      matToListR_listToMatR A _ (rect_rows A hr)]
  · rw [transpose_matToListR cast_real_id hm, matmul_matToListR cast_real_id hn hm, h2]
  · simp [matToListR, List.getD_eq_getElem?_getD, h3 hij]

/-- **List-level `scipy.linalg.qr`** (`m, n ≥ 1`, any rank): `q @ r == a`, `q.T @ q == I`
(`q` is `m × m` orthogonal) and `r` is upper-trapezoidal. -/
theorem pyScipyQrR_spec (A : List (List ℝ)) (hr : pyNumpyIsRectangular A = true)
    (hm : 0 < A.length) :
    pyNumpyMatmul (γ := ℝ) (pyScipyQrR A).1 (pyScipyQrR A).2 = A ∧
    pyNumpyMatmul (γ := ℝ) (pyNumpyTranspose (γ := ℝ) (pyScipyQrR A).1) (pyScipyQrR A).1 =
      matToListR (1 : Matrix (Fin A.length) (Fin A.length) ℝ) ∧
    ∀ (i : Fin A.length) (j : Fin (pyNumpyCols A)), (j : ℕ) < i →
      (((pyScipyQrR A).2.getD i []).getD j 0 = 0) := by
  obtain ⟨h1, h2, h3⟩ := qrFull_spec (qrInput A)
  rw [pyScipyQrR_eq A hr]
  refine ⟨?_, ?_, fun i j hij => ?_⟩
  · rw [matmul_matToListR cast_real_id hm hm, ← h1, qrInput,
      matToListR_listToMatR A _ (rect_rows A hr)]
  · rw [transpose_matToListR cast_real_id hm, matmul_matToListR cast_real_id hm hm, h2]
  · simp [matToListR, List.getD_eq_getElem?_getD, h3 i j hij]

/-- Any scalar input (`ℚ`, ints, …) is first cast to `ℝ`. -/
theorem pyNumpyQrR_cast {α : Type} [PyNumpyRealScalar α] (A : List (List α)) :
    pyNumpyQrR A = pyNumpyQrR (A.map (·.map PyNumpyRealScalar.toReal) : List (List ℝ)) := by
  conv_rhs => unfold pyNumpyQrR; rw [map_toReal_id]
  rfl

/-- **Exact Gram–Schmidt on `ℚ`, list level** (`m, n ≥ 1`, any rank): `q @ r == a`, `r` unit
upper-triangular, `q.T @ q` diagonal. -/
theorem pyGsField_spec (A : List (List ℚ)) (hr : pyNumpyIsRectangular A = true)
    (hm : 0 < A.length) (hn : 0 < pyNumpyCols A) :
    pyNumpyMatmul (γ := ℚ) (pyGsField A).1 (pyGsField A).2 = A ∧
    (∀ i j : Fin (pyNumpyCols A), j < i → ((pyGsField A).2.getD i []).getD j 0 = 0) ∧
    (∀ i : Fin (pyNumpyCols A), ((pyGsField A).2.getD i []).getD i 0 = 1) ∧
    (∀ i j : Fin (pyNumpyCols A), i ≠ j →
      ((pyNumpyMatmul (γ := ℚ) (pyNumpyTranspose (γ := ℚ) (pyGsField A).1)
        (pyGsField A).1).getD i []).getD j 0 = 0) := by
  obtain ⟨h1, h2, h3, h4⟩ := gs_spec (listToMatR A.length (pyNumpyCols A) A)
  simp only [pyGsField, hr, ite_true]
  refine ⟨?_, fun i j hij => ?_, fun i => ?_, fun i j hij => ?_⟩
  · rw [matmul_matToListR cast_rat_id hm hn, ← h1, matToListR_listToMatR A _ (rect_rows A hr)]
  · simp [matToListR, List.getD_eq_getElem?_getD, h2 hij]
  · simp [matToListR, List.getD_eq_getElem?_getD, h3 i]
  · rw [transpose_matToListR cast_rat_id hm, matmul_matToListR cast_rat_id hn hm, h4]
    simp [matToListR, List.getD_eq_getElem?_getD, diagonal_apply_ne _ hij]

end RealTheorems

end Libraries.numpy
