import PastaLean.PyAPI.PyPanic
import Libraries.numpy.NumpyDef

namespace Libraries.numpy

/-- Transpose a rectangular matrix, in the entries' own compute field. -/
def pyNumpyTranspose {α γ} [PyNumpyCompute α γ] [Zero γ] [Inhabited γ]
    (matrix : List (List α)) : List (List γ) :=
  if pyNumpyIsRectangular matrix then
    let normalized := pyNumpyArrayOver (γ := γ) matrix
    (List.range (pyNumpyCols matrix)).map (fun c =>
      normalized.map (fun row => row.getD c 0))
  else
    PastaLean.pyPanic "ValueError: transpose() expects a rectangular matrix"

/-- Element-wise binary matrix operation, computed in the field both operands join to. -/
def pyNumpyBinaryMatrix
    {α β γ : Type} [PyNumpyJoin α β γ] [Inhabited γ]
    (f : γ -> γ -> γ)
    (lhs : List (List α)) (rhs : List (List β)) : List (List γ) :=
  if pyNumpyIsRectangular lhs && pyNumpyIsRectangular rhs && pyNumpySameShape? lhs rhs then
    List.zipWith (fun lrow rrow =>
      List.zipWith f (lrow.map (PyNumpyJoin.castL (β := β)))
                     (rrow.map (PyNumpyJoin.castR (α := α)))) lhs rhs
  else
    PastaLean.pyPanic "ValueError: matrices must have the same rectangular shape"

/-- Add two matrices element-wise. -/
def pyNumpyAdd {α β γ} [PyNumpyJoin α β γ] [Add γ] [Inhabited γ]
    (lhs : List (List α)) (rhs : List (List β)) : List (List γ) :=
  pyNumpyBinaryMatrix (· + ·) lhs rhs

/-- Subtract two matrices element-wise. -/
def pyNumpySubtract {α β γ} [PyNumpyJoin α β γ] [Sub γ] [Inhabited γ]
    (lhs : List (List α)) (rhs : List (List β)) : List (List γ) :=
  pyNumpyBinaryMatrix (· - ·) lhs rhs

/-- Multiply two matrices element-wise. -/
def pyNumpyMultiply {α β γ} [PyNumpyJoin α β γ] [Mul γ] [Inhabited γ]
    (lhs : List (List α)) (rhs : List (List β)) : List (List γ) :=
  pyNumpyBinaryMatrix (· * ·) lhs rhs

/-- Scale every element in a matrix by a scalar. -/
def pyNumpyScale {α β γ} [PyNumpyJoin α β γ] [Mul γ] [Inhabited γ]
    (scalar : α) (matrix : List (List β)) : List (List γ) :=
  if pyNumpyIsRectangular matrix then
    let s : γ := PyNumpyJoin.castL (β := β) scalar
    matrix.map (fun row => row.map (fun x => s * PyNumpyJoin.castR (α := α) x))
  else
    PastaLean.pyPanic "ValueError: scale() expects a rectangular matrix"

/-- Dot product of two vectors. -/
def pyNumpyDotFloats : List Float -> List Float -> Float
  | [], [] => 0.0
  | x :: xs, y :: ys => x * y + pyNumpyDotFloats xs ys
  | _, _ => PastaLean.pyPanic "ValueError: dot() expects vectors of the same length"

/-- Dot product over an arbitrary numeric type. Only needs `+`, `*`, `0` — NOT `Field`
(crucially `Float` is not a Mathlib `Field`, but is `Add`/`Mul`/`Zero`). -/
def pyNumpyDotField {γ} [Add γ] [Mul γ] [Zero γ] [Inhabited γ] : List γ -> List γ -> γ
  | [], [] => 0
  | x :: xs, y :: ys => x * y + pyNumpyDotField xs ys
  | _, _ => PastaLean.pyPanic "ValueError: dot() expects vectors of the same length"

/-- Dot product of two vectors whose element types may DIFFER (e.g. `ℚ` data · `ℝ` weights in a
neural net under exact mode). Both element types join to a common compute type `γ` via
`PyNumpyJoin` (`(ℚ,ℝ)→ℝ`, same-type pairs → their `PyNumpyCompute` field). -/
def pyNumpyDot {α β γ} [PyNumpyJoin α β γ] [Add γ] [Mul γ] [Zero γ] [Inhabited γ]
    (lhs : List α) (rhs : List β) : γ :=
  if lhs.length = rhs.length then
    pyNumpyDotField (lhs.map (fun x => PyNumpyJoin.castL (β := β) x))
                    (rhs.map (fun y => PyNumpyJoin.castR (α := α) y))
  else
    PastaLean.pyPanic "ValueError: dot() expects vectors of the same length"

/-- Matrix multiplication, computed in the field both operands join to. -/
def pyNumpyMatmul {α β γ} [PyNumpyJoin α β γ] [Add γ] [Mul γ] [Zero γ] [Inhabited γ]
    (lhs : List (List α)) (rhs : List (List β)) : List (List γ) :=
  if pyNumpyIsRectangular lhs && pyNumpyIsRectangular rhs && pyNumpyCols lhs = pyNumpyRows rhs then
    let lhsF : List (List γ) := lhs.map (List.map (PyNumpyJoin.castL (β := β)))
    let rhsF : List (List γ) := rhs.map (List.map (PyNumpyJoin.castR (α := α)))
    let rhsT : List (List γ) :=
      (List.range (pyNumpyCols rhs)).map (fun c => rhsF.map (fun row => row.getD c 0))
    lhsF.map (fun row => rhsT.map (fun col => pyNumpyDotField row col))
  else
    PastaLean.pyPanic "ValueError: matmul() requires compatible rectangular matrices"

/-- Trace of a square matrix, in the entries' own compute field. -/
def pyNumpyTrace {α γ} [PyNumpyCompute α γ] [Add γ] [Zero γ] [Inhabited γ]
    (matrix : List (List α)) : γ :=
  if pyNumpyIsSquare matrix then
    let normalized := pyNumpyArrayOver (γ := γ) matrix
    (List.range normalized.length).foldl
      (fun acc i => acc + (normalized.getD i []).getD i 0)
      0
  else
    PastaLean.pyPanic "ValueError: trace() expects a square matrix"

/-- Euclidean norm of a vector. -/
def pyNumpyNorm {α} [PyNumpyScalar α] (xs : List α) : Float :=
  let ys := xs.map toFloat
  Float.sqrt (ys.foldl (fun acc x => acc + x * x) 0.0)

/-- Alias for Euclidean norm. -/
def pyNumpyLinalgNorm {α} [PyNumpyScalar α] (xs : List α) : Float :=
  pyNumpyNorm xs

/-- Matrix-vector product: one dot product per row. -/
def pyNumpyMulVec {γ} [Add γ] [Mul γ] [Zero γ] [Inhabited γ]
    (A : List (List γ)) (x : List γ) : List γ :=
  A.map (fun row => pyNumpyDotField row x)

end Libraries.numpy
