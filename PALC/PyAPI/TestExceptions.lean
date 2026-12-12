import PastaLean.PyAPI.Core

open PastaLean

/-! User exception parents feed `pyKindIsA`, so `except ValueError` catches `class MyError(ValueError)`. -/

#guard pyKindIsA "KeyError" "LookupError"
#guard pyKindIsA "KeyError" "Exception"
#guard pyKindIsA "JSONDecodeError" "ValueError"
#guard (pyKindIsA "ValueError" "KeyError") == false

#guard pyKindIsA "MyError" "MyError" [("MyError", "ValueError")]
#guard pyKindIsA "MyError" "ValueError" [("MyError", "ValueError")]
#guard pyKindIsA "MyError" "Exception" [("MyError", "ValueError")]
#guard (pyKindIsA "MyError" "ValueError") == false
#guard (pyKindIsA "ValueError" "MyError" [("MyError", "ValueError")]) == false

#guard pyKindIsA "Worse" "ValueError" [("MyError", "ValueError"), ("Worse", "MyError")]
#guard pyKindIsA "Worse" "MyError" [("MyError", "ValueError"), ("Worse", "MyError")]

#guard pyExcIsA (PyException.Raise "MyError" "x") "ValueError" [("MyError", "ValueError")]
#guard (pyExcIsA (PyException.Raise "TypeError" "x") "ValueError" [("MyError", "ValueError")]) == false
