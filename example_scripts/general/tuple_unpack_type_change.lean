import PastaLean
import Libraries
import Std.Tactic.Do

open PastaLean
open Libraries
open Std.Do

set_option linter.all false

set_option maxHeartbeats 200000

namespace PastaLean.User.Root

-- SSA on a type-mutating TUPLE unpack (ValidDate): `m, d, y = date[:2], …` binds strings, then
-- `m, d = int(m), int(d)` changes those two names to ints. Each mutated name is versioned
-- (`m'vN`) so `.isdigit()` stays on `String` and the later arithmetic on `Int`, instead of
-- joining both to `PyAny` (which `pyIsDecimal` cannot take).
def parse_mdy := fun (date : String) ↦
  let m := (PastaLean.pySlice date none (some (2 : Int)) none : String)
  let d := (PastaLean.pySlice date (some (3 : Int)) (some (5 : Int)) none : String)
  let y := (PastaLean.pySlice date (some (6 : Int)) none none : String)
  if
      (¬PastaLean.pyTruthy (PastaLean.pyIsDecimal m) = true ∨ ¬PastaLean.pyTruthy (PastaLean.pyIsDecimal d) = true) ∨
        ¬PastaLean.pyTruthy (PastaLean.pyIsDecimal y) = true then
    (0 : Int)
  else
    let p'_unpack_pair_1 := (PastaLean.pyInt m, PastaLean.pyInt d)
    let m'v1 := Prod.fst p'_unpack_pair_1
    let d'v2 := Prod.snd p'_unpack_pair_1
    m'v1 +ₚ d'v2 +ₚ PastaLean.pyLen y

attribute [simp, taste_ingr] parse_mdy

def parse_mdy'rn := fun (date : String) ↦
  let m := (PastaLean.pySlice date none (some (2 : Int)) none : String)
  let d := (PastaLean.pySlice date (some (3 : Int)) (some (5 : Int)) none : String)
  let y := (PastaLean.pySlice date (some (6 : Int)) none none : String)
  if
      !PastaLean.pyTruthy (PastaLean.pyIsDecimal m) || !PastaLean.pyTruthy (PastaLean.pyIsDecimal d) ||
        !PastaLean.pyTruthy (PastaLean.pyIsDecimal y) then
    (0 : Int)
  else
    let p'_unpack_pair_1 := (PastaLean.pyInt m, PastaLean.pyInt d)
    let m'v1 := Prod.fst p'_unpack_pair_1
    let d'v2 := Prod.snd p'_unpack_pair_1
    m'v1 +ₚ d'v2 +ₚ PastaLean.pyLen y

def main' :=
  ((do
      let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg (parse_mdy "03-11-2000")]
      let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg (parse_mdy "xx-yy-zzzz")]) :
    PastaLean.ProofMode.PyProofM _)

attribute [simp] main'

def main''rn :=
  ((do
      let _ ← pyPrintIO [pyPrintArg (parse_mdy'rn "03-11-2000")]
      let _ ← pyPrintIO [pyPrintArg (parse_mdy'rn "xx-yy-zzzz")]) :
    IO _)

def main : IO Unit := do
  let _ := main'
  pure ()

def main'rn : IO Unit := do
  let _ := main''rn
  pure ()

end PastaLean.User.Root
