import PastaLean
import Libraries
import Std.Tactic.Do

open PastaLean
open Libraries
open Std.Do

set_option linter.all false

set_option maxHeartbeats 200000

namespace PastaLean.User.Root

-- Walrus in an `if`-expression branch: split so the assignment runs only on that branch.
def pick := fun (c : Bool) ↦ fun (a : Int) ↦ fun (b : Int) ↦
  Id.run
    (do
      let mut x : Int := default
      if h_1 : PastaLean.pyTruthy c then 
        let mut y : Int := a +ₚ (1 : Int)
        x := y
      else
        x := b
      return x)

attribute [simp, taste_ingr] pick

def pick'rn := fun (c : Bool) ↦ fun (a : Int) ↦ fun (b : Int) ↦
  Id.run
    (do
      let mut x : Int := default
      if h_1 : PastaLean.pyTruthy c then 
        let mut y : Int := a +ₚ (1 : Int)
        x := y
      else
        x := b
      return x)

def main' :=
  ((do
      let _ ←
        PastaLean.ProofMode.pyPrintProof
            [pyPrintArg (pick Bool.true (3 : Int) (9 : Int)), pyPrintArg (pick Bool.false (3 : Int) (9 : Int))]) :
    PastaLean.ProofMode.PyProofM _)

attribute [simp] main'

def main''rn :=
  ((do
      let _ ←
        pyPrintIO
            [pyPrintArg (pick'rn Bool.true (3 : Int) (9 : Int)), pyPrintArg (pick'rn Bool.false (3 : Int) (9 : Int))]) :
    IO _)

def main : IO Unit := do
  let _ := main'
  pure ()

def main'rn : IO Unit := do
  let _ := main''rn
  pure ()

end PastaLean.User.Root
