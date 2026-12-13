import PastaLean
import Libraries
import Std.Tactic.Do

open PastaLean
open Libraries
open Std.Do

set_option linter.all false

set_option maxHeartbeats 200000

namespace PastaLean.User.Root

-- `nonlocal` rebind of a scalar: closure conversion threads `total` through `add`.
private def _accumulate'add := fun (x : Int) ↦ fun (total : Int) ↦
  let total := (total +ₚ x : Int)
  total

attribute [simp, taste_ingr] _accumulate'add

def accumulate := fun (xs : List Int) ↦
  Id.run
    (do
      let mut total : Int := (0 : Int)
      for x in (PastaLean.pyIter xs) do
        total := _accumulate'add x total
      return total)

attribute [simp, taste_ingr] accumulate

private def _accumulate'add'rn := fun (x : Int) ↦ fun (total : Int) ↦
  let total := (total +ₚ x : Int)
  total

def accumulate'rn := fun (xs : List Int) ↦
  Id.run
    (do
      let mut total : Int := (0 : Int)
      for x in (PastaLean.pyIter xs) do
        total := _accumulate'add'rn x total
      return total)

def main' :=
  ((do
      let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg (accumulate [(1 : Int), (2 : Int), (3 : Int)])]) :
    PastaLean.ProofMode.PyProofM _)

attribute [simp] main'

def main''rn :=
  ((do
      let _ ← pyPrintIO [pyPrintArg (accumulate'rn [(1 : Int), (2 : Int), (3 : Int)])]) :
    IO _)

def main : IO Unit := do
  let _ := main'
  pure ()

def main'rn : IO Unit := do
  let _ := main''rn
  pure ()

end PastaLean.User.Root
