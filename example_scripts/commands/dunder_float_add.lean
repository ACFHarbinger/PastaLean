import PastaLean
import Libraries
import Std.Tactic.Do

open PastaLean
open Libraries
open Std.Do

set_option linter.all false

set_option maxHeartbeats 200000

namespace PastaLean.User.Root

-- A dunder whose declared argument and return types are not the class: `__add__(self, other: float)
-- -> float` must be `PyHAdd C Float Float` (or `ℚ` in exact mode), not `PyHAdd C C C`.
structure Offset where
  x : Rat
  deriving Inhabited, Repr, BEq

instance : PastaLean.PyTruthy Offset where truthy _ := true

instance : PastaLean.PyBool Offset where pyBool _ := true

instance : PastaLean.PyTyped Offset where pyTypeOf _ := TypeInfer.PyType.cls "Offset"

instance : Coe Offset (Option Offset) :=
  ⟨some⟩

def Offset.new : Rat → Offset := fun (x : Rat) ↦ ({ x := x } : Offset)

def Offset.__add__ := fun (self : Offset) ↦ fun (other : Rat) ↦ self.x +ₚ other

attribute [simp, taste_ingr] Offset.__add__

instance : PastaLean.PyHAdd Offset Rat Rat where hAdd := Offset.__add__

structure Offset'rn where
  x : Float
  deriving Inhabited, Repr, BEq

instance : PastaLean.PyTruthy Offset'rn where truthy _ := true

instance : PastaLean.PyBool Offset'rn where pyBool _ := true

instance : PastaLean.PyTyped Offset'rn where pyTypeOf _ := TypeInfer.PyType.cls "Offset"

instance : Coe Offset'rn (Option Offset'rn) :=
  ⟨some⟩

def Offset'rn.new : Float → Offset'rn := fun (x : Float) ↦ ({ x := x } : Offset'rn)

def Offset'rn.__add__ := fun (self : Offset'rn) ↦ fun (other : Float) ↦ self.x +ₚ other

instance : PastaLean.PyHAdd Offset'rn Float Float where hAdd := Offset'rn.__add__

def main' :=
  ((do
      let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg (Offset.new (1.5 : Rat) +ₚ (2.5 : Rat))]) :
    PastaLean.ProofMode.PyProofM _)

attribute [simp] main'

def main''rn :=
  ((do
      let _ ← pyPrintIO [pyPrintArg (Offset'rn.new (1.5 : Float) +ₚ (2.5 : Float))]) :
    IO _)

def main : IO Unit := do
  let _ := main'
  pure ()

def main'rn : IO Unit := do
  let _ := main''rn
  pure ()

end PastaLean.User.Root
