import PastaLean

open PastaLean

/-! A list literal at an `Optional[list]` parameter. Empty `[]` is wrapped by codegen (`some []`);
a fully-typed list still coerces through `CoeHead (List α) (Option (List α))`. -/

def optionalListLen (xs : Option (List Int)) : Nat := (xs.getD []).length

#guard optionalListLen (some []) == 0
#guard optionalListLen ([(1 : Int), (2 : Int)]) == 2
#guard optionalListLen none == 0
