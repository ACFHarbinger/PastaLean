import PastaLean
import Libraries
import Std.Tactic.Do

open PastaLean
open Libraries
open Std.Do

set_option linter.all false

set_option maxHeartbeats 200000

namespace PastaLean.User.Root

-- Walrus in a `while` test is re-evaluated each iteration (sentinel 0 stops the loop).
def read_until_zero := fun (xs : List PyAny) ↦
  (show PastaLean.PyAny from
    Id.run
      (do
        let mut i : Int := (0 : Int)
        let mut total : PyAny := (0 : Int)
        while (Bool.true) do
          let mut v : PyAny := xs⦋i⦌
          if h_1 : ¬v ≠ (0 : Int) then 
            break
          total := total +ₚ v
          i := i +ₚ (1 : Int)
        return (total : PastaLean.PyAny)))

attribute [simp] read_until_zero

def read_until_zero'rn := fun (xs : List PyAny) ↦
  (show PastaLean.PyAny from
    Id.run
      (do
        let mut i : Int := (0 : Int)
        let mut total : PyAny := (0 : Int)
        while (Bool.true) do
          let mut v : PyAny := xs⦋i⦌
          if h_1 : !v != (0 : Int) then 
            break
          total := total +ₚ v
          i := i +ₚ (1 : Int)
        return (total : PastaLean.PyAny)))

def main' :=
  ((do
      let _ ←
        PastaLean.ProofMode.pyPrintProof
            [pyPrintArg (read_until_zero [(1 : Int), (2 : Int), (3 : Int), (0 : Int), (99 : Int)])]) :
    PastaLean.ProofMode.PyProofM _)

attribute [simp] main'

def main''rn :=
  ((do
      let _ ← pyPrintIO [pyPrintArg (read_until_zero'rn [(1 : Int), (2 : Int), (3 : Int), (0 : Int), (99 : Int)])]) :
    IO _)

def main : IO Unit := do
  let _ := main'
  pure ()

def main'rn : IO Unit := do
  let _ := main''rn
  pure ()

end PastaLean.User.Root
