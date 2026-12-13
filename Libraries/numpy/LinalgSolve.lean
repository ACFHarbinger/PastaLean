import Libraries.scipy.LinalgLu
import Libraries.numpy.LinearAlgebra

/-!
# `numpy.linalg.det` / `inv` / `solve` — LU twins

The old Float Laplace `det` and 1×1/2×2 `inv` are replaced by the verified LU
factorization (`Libraries.scipy.LU`). The **provable** twin is `pyLuDetField` /
`pyLuInvField` / `pyLuSolveMatField` (any ordered field). The **runnable** twin
is the in-place array LU (`luDetArray` / `luSolveMatArray`).
-/

namespace Libraries.numpy

open Libraries.scipy

/-- `numpy.linalg.det(a)`. -/
def pyNumpyDet {α γ : Type} [PyNumpyCompute α γ] [PyLinalgDet γ] (m : List (List α)) : γ :=
  PyLinalgDet.det (m.map (fun row => row.map PyNumpyCompute.cast))

/-- `numpy.linalg.inv(a)`. -/
def pyNumpyInv {α γ : Type} [PyNumpyCompute α γ] [PyLinalgInv γ] (m : List (List α)) :
    List (List γ) :=
  PyLinalgInv.inv (m.map (fun row => row.map PyNumpyCompute.cast))

/-- `numpy.linalg.solve(a, b)` with a 2-D right-hand side. -/
def pyNumpySolve {α γ : Type} [PyNumpyCompute α γ] [PyLinalgSolve γ]
    (a b : List (List α)) : List (List γ) :=
  PyLinalgSolve.solve (a.map (fun row => row.map PyNumpyCompute.cast))
    (b.map (fun row => row.map PyNumpyCompute.cast))

end Libraries.numpy
