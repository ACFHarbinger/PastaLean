import PastaLean
import Libraries
import Std.Tactic.Do

open PastaLean
open Libraries
open Std.Do

set_option linter.all false

set_option maxHeartbeats 200000

namespace PastaLean.User.Root

-- Tuple-unpack in a comprehension over `zip` of float lists. Index form `xs[i]*ys[i]` already
-- compiled; the unpack form used to ascribe `ℚ × ℚ` over a `List (Float × Float)` iterable.
def dot := fun (xs : List Rat) ↦ fun (ys : List Rat) ↦
  (show Rat from
    PastaLean.pySum
      ((PastaLean.pyIter (PastaLean.pyZip xs ys)).map fun (p'_pair_1 : Rat × Rat) =>
        let a := Prod.fst p'_pair_1;
        let b := Prod.snd p'_pair_1;
        a *ₚ b))

attribute [simp, taste_ingr] dot

def dot'rn := fun (xs : List Float) ↦ fun (ys : List Float) ↦
  (show Float from
    PastaLean.pySum
      ((PastaLean.pyIter (PastaLean.pyZip xs ys)).map fun (p'_pair_1 : Float × Float) =>
        let a := Prod.fst p'_pair_1;
        let b := Prod.snd p'_pair_1;
        a *ₚ b))

def main' :=
  ((do
      let _ ←
        PastaLean.ProofMode.pyPrintProof
            [pyPrintArg (dot [(1.0 : Rat), (2.0 : Rat), (3.0 : Rat)] [(4.0 : Rat), (5.0 : Rat), (6.0 : Rat)])]) :
    PastaLean.ProofMode.PyProofM _)

attribute [simp] main'

def main''rn :=
  ((do
      let _ ←
        pyPrintIO
            [pyPrintArg
                (dot'rn [(1.0 : Float), (2.0 : Float), (3.0 : Float)] [(4.0 : Float), (5.0 : Float), (6.0 : Float)])]) :
    IO _)

def main : IO Unit := do
  let _ := main'
  pure ()

def main'rn : IO Unit := do
  let _ := main''rn
  pure ()

end PastaLean.User.Root
