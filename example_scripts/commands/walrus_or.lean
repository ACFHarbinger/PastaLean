import PastaLean
import Libraries
import Std.Tactic.Do

open PastaLean
open Libraries
open Std.Do

set_option linter.all false

set_option maxHeartbeats 200000

namespace PastaLean.User.Root

-- Walrus in an `or`-test: the right operand must NOT run when the left is truthy
-- (`xs[0]` would IndexError on an empty list).
def first_or_compute := fun (flag : Bool) ↦ fun (xs : List PyAny) ↦
  (show PastaLean.PyAny from
    Id.run
      (do
        let mut n : PyAny := PastaLean.PyAny.none
        let mut p'_or_1 : Bool := !!PastaLean.pyTruthy flag
        if h_1 : ¬PastaLean.pyTruthy p'_or_1 = true then 
          n := xs⦋(0 : Int)⦌
          p'_or_1 := !!decide (n > (0 : Int))
        if h_2 : PastaLean.pyTruthy p'_or_1 then 
          let p'_ret_1 := (if PastaLean.pyTruthy flag then (1 : Int) else n : PastaLean.PyAny)
          return p'_ret_1
        return ((0 : Int) : PastaLean.PyAny)))

attribute [simp] first_or_compute

def first_or_compute'rn := fun (flag : Bool) ↦ fun (xs : List PyAny) ↦
  (show PastaLean.PyAny from
    Id.run
      (do
        let mut n : PyAny := PastaLean.PyAny.none
        let mut p'_or_1 : Bool := !!PastaLean.pyTruthy flag
        if h_1 : !PastaLean.pyTruthy p'_or_1 then 
          n := xs⦋(0 : Int)⦌
          p'_or_1 := !!decide (n > (0 : Int))
        if h_2 : PastaLean.pyTruthy p'_or_1 then 
          let p'_ret_1 := (if PastaLean.pyTruthy flag then (1 : Int) else n : PastaLean.PyAny)
          return p'_ret_1
        return ((0 : Int) : PastaLean.PyAny)))

def main' :=
  ((do
      let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg (first_or_compute Bool.true [])]
      let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg (first_or_compute Bool.false [(7 : Int)])]
      let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg (first_or_compute Bool.false [(0 : Int)])]) :
    PastaLean.ProofMode.PyProofM _)

attribute [simp] main'

def main''rn :=
  ((do
      let _ ← pyPrintIO [pyPrintArg (first_or_compute'rn Bool.true [])]
      let _ ← pyPrintIO [pyPrintArg (first_or_compute'rn Bool.false [(7 : Int)])]
      let _ ← pyPrintIO [pyPrintArg (first_or_compute'rn Bool.false [(0 : Int)])]) :
    IO _)

def main : IO Unit := do
  let _ := main'
  pure ()

def main'rn : IO Unit := do
  let _ := main''rn
  pure ()

end PastaLean.User.Root
