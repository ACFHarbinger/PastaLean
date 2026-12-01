import Mathlib

/-!
# Matrix materialization

Store a matrix's entries in a `Vector` table. Mathematically the identity
(`materialize_eq`); computationally it stops closures from nesting, so `#eval`
of a recursive matrix algorithm is polynomial in the dimension instead of
exponential. Shared by the LU, Cholesky and QR twins.
-/

namespace Libraries.Linalg

/-- Copy `M` into a table and read it back. -/
def materialize {m n : ℕ} {α : Type*} (M : Matrix (Fin m) (Fin n) α) :
    Matrix (Fin m) (Fin n) α :=
  let t := Vector.ofFn fun i => Vector.ofFn fun j => M i j
  Matrix.of fun i j => (t.get i).get j

@[simp] theorem materialize_eq {m n : ℕ} {α : Type*} (M : Matrix (Fin m) (Fin n) α) :
    materialize M = M := by
  ext i j
  simp [materialize]

end Libraries.Linalg
