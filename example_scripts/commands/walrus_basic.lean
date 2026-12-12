import PastaLean
import Libraries
import Std.Tactic.Do

open PastaLean
open Libraries
open Std.Do

set_option linter.all false

set_option maxHeartbeats 200000

namespace PastaLean.User.Root

-- Unconditional walrus: hoisted to an assignment before the enclosing statement.
def bind := fun (n : Int) ↦
  let x := (n +ₚ (1 : Int) : Int)
  if x > (0 : Int) then x *ₚ (2 : Int) else (0 : Int)

attribute [simp, taste_ingr] bind

def bind'rn := fun (n : Int) ↦
  let x := (n +ₚ (1 : Int) : Int)
  if x > (0 : Int) then x *ₚ (2 : Int) else (0 : Int)

def twice := fun (n : Int) ↦
  let y := (n : Int)
  y +ₚ y

attribute [simp, taste_ingr] twice

def twice'rn := fun (n : Int) ↦
  let y := (n : Int)
  y +ₚ y

def main' :=
  ((do
      let _ ←
        PastaLean.ProofMode.pyPrintProof
            [pyPrintArg (bind (3 : Int)), pyPrintArg (bind (-(2 : Int))), pyPrintArg (twice (5 : Int))]) :
    PastaLean.ProofMode.PyProofM _)

attribute [simp] main'

def main''rn :=
  ((do
      let _ ←
        pyPrintIO
            [pyPrintArg (bind'rn (3 : Int)), pyPrintArg (bind'rn (-(2 : Int))), pyPrintArg (twice'rn (5 : Int))]) :
    IO _)

def main : IO Unit := do
  let _ := main'
  pure ()

def main'rn : IO Unit := do
  let _ := main''rn
  pure ()

end PastaLean.User.Root
