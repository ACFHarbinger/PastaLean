import PastaLean
import Libraries
import Std.Tactic.Do

open PastaLean
open Libraries
open Std.Do

set_option linter.all false

set_option maxHeartbeats 200000

namespace PastaLean.User.Root

-- Walrus in a comprehension: unfolded to a loop so each `:=` runs per iteration.
def positives := fun (xs : List Int) ↦
  Id.run
    (do
      let mut p'_comp_1 : List Int := []
      for x in (PastaLean.pyIter xs) do
        let mut y : Int := x *ₚ (2 : Int)
        if h_1 : y > (10 : Int) then 
          p'_comp_1 := PastaLean.pyAppend p'_comp_1 y
      return p'_comp_1)

attribute [simp, taste_ingr] positives

def positives'rn := fun (xs : List Int) ↦
  Id.run
    (do
      let mut p'_comp_1 : List Int := []
      for x in (PastaLean.pyIter xs) do
        let mut y : Int := x *ₚ (2 : Int)
        if h_1 : y > (10 : Int) then 
          p'_comp_1 := PastaLean.pyAppend p'_comp_1 y
      return p'_comp_1)

def doubled := fun (xs : List Int) ↦
  Id.run
    (do
      let mut p'_comp_2 : List Int := []
      for x in (PastaLean.pyIter xs) do
        let mut y : Int := x +ₚ (1 : Int)
        p'_comp_2 := PastaLean.pyAppend p'_comp_2 y
      return p'_comp_2)

attribute [simp, taste_ingr] doubled

def doubled'rn := fun (xs : List Int) ↦
  Id.run
    (do
      let mut p'_comp_2 : List Int := []
      for x in (PastaLean.pyIter xs) do
        let mut y : Int := x +ₚ (1 : Int)
        p'_comp_2 := PastaLean.pyAppend p'_comp_2 y
      return p'_comp_2)

def main' :=
  ((do
      let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg (positives [(3 : Int), (6 : Int), (8 : Int), (1 : Int)])]
      let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg (doubled [(10 : Int), (20 : Int)])]) :
    PastaLean.ProofMode.PyProofM _)

attribute [simp] main'

def main''rn :=
  ((do
      let _ ← pyPrintIO [pyPrintArg (positives'rn [(3 : Int), (6 : Int), (8 : Int), (1 : Int)])]
      let _ ← pyPrintIO [pyPrintArg (doubled'rn [(10 : Int), (20 : Int)])]) :
    IO _)

def main : IO Unit := do
  let _ := main'
  pure ()

def main'rn : IO Unit := do
  let _ := main''rn
  pure ()

end PastaLean.User.Root
