import TypeInfer.PyType
import PastaLean.Imports
import Libraries.scipy.ScipyDef
import Libraries.scipy.LinalgLu
import Libraries.numpy.LinalgCholesky
import Libraries.numpy.LinalgQR
import Libraries.numpy.LinalgEigh
import Libraries.numpy.LinalgSvd
import Libraries.Behaviour

namespace Libraries.scipy

/-- Library-local registry for Python's `scipy` members (flattened across its submodules
`special` / `constants` / `stats` / `linalg`). -/
def pythonScipyMemberMap? (member : String) : Option Lean.Name :=
  match member with
  -- scipy.constants
  | "pi" => some ``pyScipyPi
  | "golden" => some ``pyScipyGolden
  | "golden_ratio" => some ``pyScipyGolden
  -- scipy.special
  | "factorial" => some ``pyScipyFactorial
  | "comb" => some ``pyScipyComb
  | "perm" => some ``pyScipyPerm
  | "gamma" => some ``pyScipyGamma
  | "erf" => some ``pyScipyErf
  -- scipy.stats
  | "tmean" => some ``pyScipyTmean
  | "gmean" => some ``pyScipyGmean
  | "hmean" => some ``pyScipyHmean
  -- scipy.linalg
  | "norm" => some ``pyScipyNorm
  | "det" => some ``pyScipyLinalgDet
  | "inv" => some ``pyScipyLinalgInv
  | "solve" => some ``pyScipyLinalgSolve
  | "lu" => some ``pyScipyLinalgLu
  | "cholesky" => some ``Libraries.numpy.pyScipyCholesky
  | "qr" => some ``Libraries.numpy.pyScipyQr
  | "eigh" => some ``Libraries.numpy.pyScipyEigh
  | "eigvalsh" => some ``Libraries.numpy.pyScipyEigvalsh
  | "svd" => some ``Libraries.numpy.pyScipySvd
  | "svdvals" => some ``Libraries.numpy.pyScipySvdvals
  -- scipy.integrate
  | "odeint" => some ``pyScipyOdeint
  | _ => none

/-- Exact (`ℝ`) versions of scipy scalar members, used in the default numeric mode.
`none` for everything else (those keep their regular `pythonScipyMemberMap?` mapping). -/
def pythonScipyMemberMapReal? (member : String) : Option Lean.Name :=
  match member with
  | "pi" => some ``pyScipyPiR
  | "gamma" => some ``pyScipyGammaR
  | "gmean" => some ``pyScipyGmeanR
  | "norm" => some ``pyScipyNormR
  | "cholesky" => some ``Libraries.numpy.pyScipyCholeskyR
  | "qr" => some ``Libraries.numpy.pyScipyQrR
  | "eigh" => some ``Libraries.numpy.pyScipyEighR
  | "eigvalsh" => some ``Libraries.numpy.pyScipyEigvalshR
  | "svd" => some ``Libraries.numpy.pyScipySvdR
  | "svdvals" => some ``Libraries.numpy.pyScipySvdvalsR
  | _ => none

-- `scipyBehaviour?` (type-inference return shapes) moved to `Libraries/TypeBehaviour.lean`.

end Libraries.scipy
