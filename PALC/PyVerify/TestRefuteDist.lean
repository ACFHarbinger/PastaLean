import PastaLean.PyVerify.Refute.Coverage
import PastaLean.PyAPI.Sets

open PastaLean PastaLean.Refute

/-! Distances for the coverage-guided search: `≤` / `Nat.ble`, `%`, and membership in a
`Std.HashMap` / `PySet`. A `#guard` here fails `lake build palc`. -/

/-! ### `distLeInt` is `Nat.ble` / `Int.decLe` (`n ≤ m`) -/

#guard distLeInt 3 10 == (0, 8)
#guard distLeInt 10 10 == (0, 1)
#guard distLeInt 11 10 == (1, 0)
#guard Nat.ble 3 10 == ((distLeInt 3 10).1 == 0)
#guard (!Nat.ble 11 10) == ((distLeInt 11 10).1 != 0)
#guard decide ((3 : Int) ≤ 10) == ((distLeInt 3 10).1 == 0)
#guard distLtInt 3 10 == (0, 7)
#guard distLtInt 10 10 == (1, 0)

/-! ### `a % m == target`: circular residue distance, and a splice target on the class -/

#guard (distModEq 0 997 13).1 == 13
#guard distModEq 13 997 13 == (0, 1)
#guard (distModEq 14 997 13).1 == 1
#guard distModEq (13 + 997) 997 13 == (0, 1)
#guard distModEq (-1) 5 4 == (0, 1)   -- Python: (-1) % 5 == 4
#guard distModEq 0 0 5 == distEqInt 0 5

/-! ### HashMap / PySet membership, same nearest-element gradient as a list -/

#guard distInHashMapInt (Std.HashMap.ofList ([ (1, 0), (10, 0), (100, 0) ] : List (Int × Int))) 12
      == distInListInt ([1, 10, 100] : List Int) 12
#guard distInHashMapInt (Std.HashMap.ofList ([ ((1 : Int), "a") ])) 1 == (0, 1)
#guard distInHashMapStr (Std.HashMap.ofList ([ ("age", (1 : Int)), ("name", 2) ])) "age" == (0, 1)
#guard distInSetInt (pySetFromList ([1, 10, 100] : List Int)) 12
      == distInListInt ([1, 10, 100] : List Int) 12
#guard distInSetInt (pySetFromList ([7] : List Int)) 7 == (0, 1)
#guard distInSetStr (pySetFromList ["a", "ab"]) "a" == (0, 1)
#guard (distInHashMapInt (Std.HashMap.ofList ([] : List (Int × Int))) 5).1 != 0
