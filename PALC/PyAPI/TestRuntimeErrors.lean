import PastaLean.PyAPI.Core
import PastaLean.PyAPI.Lists
import PastaLean.PyAPI.Sets
import PastaLean.PyAPI.Builtins.Casting
import PastaLean.PyAPI.Builtins.Eval
import PastaLean.PyAPI.CommonProtocols.Pop
import PastaLean.PyAPI.CommonProtocols.GetItem
import PastaLean.PyAPI.CommonProtocols.Index
import PastaLean.PyAPI.Operators

/-! Happy paths for runtime functions whose error cases used to return a silent default.
The matching CPython exception *types* are the oracle in `tests/test_pyapi_errors.py`. -/

open PastaLean

#guard pyIntBase "0b1010" 2 == 10
#guard pyIntBase "0x10" 0 == 16
#guard pyIntBase "1_0" 10 == 10
#guard pyParseIntBase? "12" 2 == none
#guard pyEval "2+3*4-5" == 9
#guard pySliceSetStep [0, 1, 2, 3, 4, 5] none none (some 2) [9, 9, 9] == [9, 1, 9, 3, 9, 5]
#guard pyListIndex [10, 20, 30] 30 (1 : Int) == 2
#guard pyPopValue [10, 20, 30] == 30
#guard pyPopRest [10, 20, 30] == [10, 20]
#guard pyGetItem "ab" (1 : Int) == "b"
#guard pyFloorDiv (7 : Int) (2 : Int) == 3
#guard pyRange 5 0 2 == [0, 2, 4]
