import PastaLean.PyAPI.TasteIngr
import PastaLean.PyVerify.HelperLemmas
import Libraries.scipy.LUCore
import Libraries.scipy.LURect
import Libraries.scipy.LinalgLu
import Libraries.numpy.CholeskyCore
import Libraries.numpy.LinalgCholesky
import Libraries.numpy.QRCore
import Libraries.numpy.LinalgQR
import Libraries.numpy.EighCore
import Libraries.numpy.SvdCore

/-!
# `taste?` ingredients for the verified factorizations

`@[taste_ingr]` puts a lemma in the simp set `--prove-asserts` searches.
Reconstruction equations are not global `@[simp]` lemmas: several have a bare
matrix on the left-hand side, which would rewrite every goal.
-/

/-- Python `all(len(row) == len(a) for row in a)` is the square hypothesis of
`pyScipyLinalgLu_reconstruct` (`p @ l @ u == a`). -/
@[taste_ingr] theorem pyScipyLinalgLu_reconstruct_pyLen (a : List (List ℚ))
    (h : ∀ row ∈ PastaLean.pyIter a, PastaLean.pyLen row = PastaLean.pyLen a) :
    Libraries.numpy.pyNumpyMatmul (γ := ℚ)
      (Libraries.numpy.pyNumpyMatmul (γ := ℚ) (Libraries.scipy.pyScipyLinalgLu (γ := ℚ) a).1
        (Libraries.scipy.pyScipyLinalgLu (γ := ℚ) a).2.1)
      (Libraries.scipy.pyScipyLinalgLu (γ := ℚ) a).2.2 = a := by
  apply Libraries.scipy.pyScipyLinalgLu_reconstruct
  intro row hmem
  have hmem' : row ∈ PastaLean.pyIter a := by simpa [PastaLean.pyIter_list] using hmem
  have hr := h row hmem'
  have hr' : (row.length : Int) = (a.length : Int) := by
    simpa [PastaLean.pyLen, PastaLean.PyLen.pyLen] using hr
  exact_mod_cast hr'

/-- `numpy.linalg.qr` on `[[1]]` reconstructs it. No side conditions: the shape goals are `decide`. -/
@[taste_ingr] theorem pyNumpyQrR_one :
    Libraries.numpy.pyNumpyMatmul (γ := ℝ)
      (Libraries.numpy.pyNumpyQrR ([[1]] : List (List ℝ))).1
      (Libraries.numpy.pyNumpyQrR [[1]]).2 = [[1]] := by
  have hr : Libraries.numpy.pyNumpyIsRectangular ([[1]] : List (List ℝ)) = true := by decide
  have hn : 0 < Libraries.numpy.pyNumpyCols ([[1]] : List (List ℝ)) := by decide
  have h : Libraries.numpy.pyNumpyCols ([[1]] : List (List ℝ)) ≤ ([[1]] : List (List ℝ)).length := by
    decide
  exact (Libraries.numpy.pyNumpyQrR_spec ([[1]] : List (List ℝ)) hr hn h).1

/-- `q @ r == a` for numpy's reduced QR. -/
@[taste_ingr] theorem pyNumpyQrR_mul (A : List (List ℝ))
    (hr : Libraries.numpy.pyNumpyIsRectangular A = true)
    (hn : 0 < Libraries.numpy.pyNumpyCols A) (h : Libraries.numpy.pyNumpyCols A ≤ A.length) :
    Libraries.numpy.pyNumpyMatmul (γ := ℝ) (Libraries.numpy.pyNumpyQrR A).1
      (Libraries.numpy.pyNumpyQrR A).2 = A :=
  (Libraries.numpy.pyNumpyQrR_spec A hr hn h).1

/-- `q @ r == a` for scipy's full QR. -/
@[taste_ingr] theorem pyScipyQrR_mul (A : List (List ℝ))
    (hr : Libraries.numpy.pyNumpyIsRectangular A = true) (hm : 0 < A.length) :
    Libraries.numpy.pyNumpyMatmul (γ := ℝ) (Libraries.numpy.pyScipyQrR A).1
      (Libraries.numpy.pyScipyQrR A).2 = A :=
  (Libraries.numpy.pyScipyQrR_spec A hr hm).1

/-- `q @ r == a` for exact Gram–Schmidt on `ℚ`. -/
@[taste_ingr] theorem pyGsField_mul (A : List (List ℚ))
    (hr : Libraries.numpy.pyNumpyIsRectangular A = true)
    (hm : 0 < A.length) (hn : 0 < Libraries.numpy.pyNumpyCols A) :
    Libraries.numpy.pyNumpyMatmul (γ := ℚ) (Libraries.numpy.pyGsField A).1
      (Libraries.numpy.pyGsField A).2 = A :=
  (Libraries.numpy.pyGsField_spec A hr hm hn).1

/-- `l @ l.T == a` for a symmetric positive-definite input. -/
@[taste_ingr] theorem pyNumpyCholeskyR_mul (A : List (List ℝ))
    (hsq : Libraries.numpy.pyNumpyIsSquare A = true)
    (hpd : (Libraries.scipy.listToMat A.length A).PosDef) :
    Libraries.numpy.pyNumpyMatmul (γ := ℝ) (Libraries.numpy.pyNumpyCholeskyR A)
      (Libraries.numpy.pyNumpyTranspose (γ := ℝ) (Libraries.numpy.pyNumpyCholeskyR A)) = A :=
  (Libraries.numpy.pyNumpyCholeskyR_spec A hsq hpd).1

attribute [taste_ingr]
  Libraries.scipy.pyScipyLinalgLu_reconstruct
  Libraries.scipy.pyLuDetField_det
  Libraries.scipy.pyLuInvField_mul
  Libraries.scipy.pyLuInvField_mul_left
  Libraries.scipy.pyLuSolveField_mul
  Libraries.scipy.pyLuSolveMatField_mul
  Libraries.scipy.pyLuField_reconstruct_rect
  Libraries.numpy.pyNumpyQrR_spec
  Libraries.numpy.pyScipyQrR_spec
  Libraries.numpy.pyGsField_spec
  Libraries.numpy.pyNumpyCholeskyR_spec
  Libraries.scipy.LU.lu_perm_mul
  Libraries.scipy.LU.lu_scipy
  Libraries.scipy.LU.lu_det
  Libraries.scipy.LU.lu_det_mul
  Libraries.scipy.LU.lu_L_det
  Libraries.scipy.LU.lu_U_det
  Libraries.scipy.LU.lu_det_factors
  Libraries.scipy.LU.lu_forward
  Libraries.scipy.LU.lu_back
  Libraries.scipy.LU.luSolve_mulVec
  Libraries.scipy.LU.luInv_mul
  Libraries.scipy.LU.luInv_mul_left
  Libraries.scipy.LU.luRect_perm_mul
  Libraries.scipy.LU.luRect_scipy
  Libraries.scipy.LU.luRect_k
  Libraries.numpy.Cholesky.ldl_spec
  Libraries.numpy.Cholesky.chol_spec
  Libraries.numpy.QR.qrFull_spec
  Libraries.numpy.QR.qrThin_spec
  Libraries.numpy.QR.gs_spec
  Libraries.numpy.Eigh.eigh_spec
  Libraries.numpy.Svd.svd_isSVD
  Libraries.scipy.LU.lu_L_diag
