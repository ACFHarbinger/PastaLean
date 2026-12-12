import PastaLean
import Libraries
import Std.Tactic.Do

open PastaLean
open Libraries
open Std.Do

set_option linter.all false

set_option maxHeartbeats 200000

namespace PastaLean.User.Root

-- Mutating `global`: the name is threaded through the call graph (like `nonlocal`).
-- `bump` rebinds `counter`; `main` sees the updates on subsequent calls and reads.
def counter :=
  (0 : Int)

def bump := fun (k : Int) ↦ fun counter ↦
  let counter := counter +ₚ k
  (counter, counter)

attribute [simp, taste_ingr] bump

def bump'rn := fun (k : Int) ↦ fun counter ↦
  let counter := counter +ₚ k
  (counter, counter)

def main' :=
  ((do
      let mut counter : Int := counter
      let p'_unpack_value_1 := bump (2 : Int) counter
      let p'_unpack_pair_1 := p'_unpack_value_1
      counter := Prod.snd p'_unpack_pair_1
      let mut p'_gthr_1 := Prod.fst p'_unpack_pair_1
      let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg p'_gthr_1]
      let p'_unpack_value_2 := bump (3 : Int) counter
      let p'_unpack_pair_2 := p'_unpack_value_2
      counter := Prod.snd p'_unpack_pair_2
      let mut p'_gthr_2 := Prod.fst p'_unpack_pair_2
      let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg p'_gthr_2]
      let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg counter]) :
    PastaLean.ProofMode.PyProofM _)

attribute [simp] main'

def main''rn :=
  ((do
      let mut counter : Int := counter
      let p'_unpack_value_1 := bump'rn (2 : Int) counter
      let p'_unpack_pair_1 := p'_unpack_value_1
      counter := Prod.snd p'_unpack_pair_1
      let mut p'_gthr_1 := Prod.fst p'_unpack_pair_1
      let _ ← pyPrintIO [pyPrintArg p'_gthr_1]
      let p'_unpack_value_2 := bump'rn (3 : Int) counter
      let p'_unpack_pair_2 := p'_unpack_value_2
      counter := Prod.snd p'_unpack_pair_2
      let mut p'_gthr_2 := Prod.fst p'_unpack_pair_2
      let _ ← pyPrintIO [pyPrintArg p'_gthr_2]
      let _ ← pyPrintIO [pyPrintArg counter]) :
    IO _)

def main : IO Unit := do
  let _ := main'
  pure ()

def main'rn : IO Unit := do
  let _ := main''rn
  pure ()

end PastaLean.User.Root
