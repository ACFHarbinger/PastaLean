import PastaLean.PyAPI.TasteIngr
import Libraries.scipy.LUCore
import Libraries.scipy.LURect
import Libraries.numpy.CholeskyCore
import Libraries.numpy.QRCore
import Libraries.numpy.EighCore
import Libraries.numpy.SvdCore

/-!
# `taste?` ingredients for the verified factorizations

`@[taste_ingr]` puts a lemma in the simp set `--prove-asserts` searches.
Reconstruction equations are not global `@[simp]` lemmas: several have a bare
matrix on the left-hand side, which would rewrite every goal.
-/

attribute [taste_ingr]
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
