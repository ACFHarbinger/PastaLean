import PastaLean
import Libraries
import Std.Tactic.Do

open PastaLean
open Libraries
open Std.Do

set_option linter.all false

set_option maxHeartbeats 200000

namespace PastaLean.User.Root

-- A list literal coerced to an `Optional[list]` parameter (`count([])`) must not stick on the
-- empty list's element type.
def count := fun (xs : Option (List Int)) ↦ if PastaLean.pyIsNone xs then -(1 : Int) else PastaLean.pyLen xs

attribute [simp, taste_ingr] count

def count'rn := fun (xs : Option (List Int)) ↦ if PastaLean.pyIsNone xs then -(1 : Int) else PastaLean.pyLen xs

def main' :=
  ((do
      let _ ←
        PastaLean.ProofMode.pyPrintProof
            [pyPrintArg (count Option.none), pyPrintArg (count (Option.some [(1 : Int), (2 : Int)])),
              pyPrintArg (count (Option.some []))]) :
    PastaLean.ProofMode.PyProofM _)

attribute [simp] main'

def main''rn :=
  ((do
      let _ ←
        pyPrintIO
            [pyPrintArg (count'rn Option.none), pyPrintArg (count'rn (Option.some [(1 : Int), (2 : Int)])),
              pyPrintArg (count'rn (Option.some []))]) :
    IO _)

def main : IO Unit := do
  let _ := main'
  pure ()

def main'rn : IO Unit := do
  let _ := main''rn
  pure ()

end PastaLean.User.Root
