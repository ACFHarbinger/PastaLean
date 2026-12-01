import Libraries.scipy.LinalgLu

/-!
# Regression checks for LU det / inv / solve and rectangular LU

Evaluated by `lake build` (`#guard`). Axiom audit is `#print axioms` below.
-/

namespace Libraries.scipy

open Libraries.numpy Libraries.scipy.LU

-- det [[1,2],[3,4]] = -2 ; the 3×3 example from the scipy tests is 9.
#guard pyLuDetField ([[1, 2], [3, 4]] : List (List ℚ)) = -2
#guard pyLuDetField ([[2, 0, 1], [1, 3, 2], [1, 0, 2]] : List (List ℚ)) = 9

-- A @ inv(A) = I
#guard pyNumpyMatmul (γ := ℚ)
    ([[1, 2], [3, 4]] : List (List ℚ))
    (pyLuInvField ([[1, 2], [3, 4]] : List (List ℚ))) =
  [[1, 0], [0, 1]]

-- forward/back substitution
#guard pyLuSolveField ([[1, 2], [3, 4]] : List (List ℚ)) [5, 6] = [-4, (9 : ℚ) / 2]

-- rectangular (wide and tall): P @ L @ U = A, field twin and Float-generic array twin over ℚ
#guard
  let A : List (List ℚ) := [[1, 2, 3], [4, 5, 6]]
  let r := pyLuField A
  pyNumpyMatmul (γ := ℚ) (pyNumpyMatmul (γ := ℚ) r.1 r.2.1) r.2.2 = A

#guard
  let A : List (List ℚ) := [[1, 2], [3, 4], [5, 6]]
  let r := pyLuField A
  pyNumpyMatmul (γ := ℚ) (pyNumpyMatmul (γ := ℚ) r.1 r.2.1) r.2.2 = A

#guard
  let A : List (List ℚ) := [[1, 2], [3, 4], [5, 6]]
  let r := pyLuArrayRectLists (γ := ℚ) A
  pyNumpyMatmul (γ := ℚ) (pyNumpyMatmul (γ := ℚ) r.1 r.2.1) r.2.2 = A

-- square factors are unchanged: the square branch of `pyLuField` still reconstructs
#guard
  let A : List (List ℚ) := [[1, 2], [3, 4]]
  let r := pyLuField A
  pyNumpyMatmul (γ := ℚ) (pyNumpyMatmul (γ := ℚ) r.1 r.2.1) r.2.2 = A

#print axioms lu_det_factors
#print axioms luSolve_mulVec
#print axioms luInv_mul
#print axioms luRect_perm_mul
#print axioms luRect_k
#print axioms luRect_L_lower
#print axioms luRect_L_unit
#print axioms luRect_U_upper
#print axioms pyLuDetField_det
#print axioms pyLuInvField_mul

end Libraries.scipy
