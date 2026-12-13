import PastaLean
import Libraries
import Std.Tactic.Do

open PastaLean
open Libraries
open Std.Do

set_option linter.all false

set_option maxHeartbeats 200000

namespace PastaLean.User.Root

-- Callee parameter types flow back to callers that pass a parameter through.
-- `f`'s `d` is inferred `dict[str, int]` from the store; `g` and `h` only forward `d`,
-- so they get the same type (otherwise Lean would see an untyped binder at `g`/`h`).
def f := fun (d : Std.HashMap String Int) ↦
  Id.run
    (do
      let mut d := d
      d := PastaLean.pySetItem d "a" (1 : Int)
      let p'_ret_1 := d⦋"a"⦌
      return p'_ret_1)

attribute [simp, taste_ingr] f

def f'rn := fun (d : Std.HashMap String Int) ↦
  Id.run
    (do
      let mut d := d
      d := PastaLean.pySetItem d "a" (1 : Int)
      let p'_ret_1 := d⦋"a"⦌
      return p'_ret_1)

def g := fun (d : Std.HashMap String Int) ↦ f d

attribute [simp, taste_ingr] g

def g'rn := fun (d : Std.HashMap String Int) ↦ f'rn d

def h := fun (d : Std.HashMap String Int) ↦ g d

attribute [simp, taste_ingr] h

def h'rn := fun (d : Std.HashMap String Int) ↦ g'rn d

def inc := fun (n : Int) ↦ n +ₚ (1 : Int)

attribute [simp, taste_ingr] inc

def inc'rn := fun (n : Int) ↦ n +ₚ (1 : Int)

def twice_inc := fun (n : Int) ↦ inc (inc n)

attribute [simp, taste_ingr] twice_inc

def twice_inc'rn := fun (n : Int) ↦ inc'rn (inc'rn n)

def main' :=
  ((do
      let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg (h (Std.HashMap.ofList [("a", (0 : Int))]))]
      let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg (twice_inc (3 : Int))]) :
    PastaLean.ProofMode.PyProofM _)

attribute [simp] main'

def main''rn :=
  ((do
      let _ ← pyPrintIO [pyPrintArg (h'rn (Std.HashMap.ofList [("a", (0 : Int))]))]
      let _ ← pyPrintIO [pyPrintArg (twice_inc'rn (3 : Int))]) :
    IO _)

def main : IO Unit := do
  let _ := main'
  pure ()

def main'rn : IO Unit := do
  let _ := main''rn
  pure ()

end PastaLean.User.Root
