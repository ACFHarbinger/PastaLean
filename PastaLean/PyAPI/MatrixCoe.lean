import Mathlib.Data.Real.Basic

/-!
`List (List ℚ)` coerces to `List (List ℝ)`, so a contract `Ensures(Result() == a)`
type-checks when a library call returns a real matrix and `a` is still rational.
-/

namespace PastaLean

instance : CoeTail (List (List ℚ)) (List (List ℝ)) where
  coe xs := xs.map (fun row => row.map Rat.cast)

end PastaLean
