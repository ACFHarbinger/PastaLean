import PastaLean
import Libraries
import Std.Tactic.Do

open PastaLean
open Libraries
open Std.Do

set_option linter.all false

set_option maxHeartbeats 200000

namespace PastaLean.User.Root

-- `with` desugars to `__enter__` / `try`/`finally` `__exit__`. The manager returns a
-- value (no aliasing required); `__exit__` is a no-op that does not suppress.
structure Box where
  deriving Inhabited, Repr, BEq

instance : PastaLean.PyTruthy Box where truthy _ := true

instance : PastaLean.PyBool Box where pyBool _ := true

instance : PastaLean.PyTyped Box where pyTypeOf _ := TypeInfer.PyType.cls "Box"

instance : Coe Box (Option Box) :=
  ⟨some⟩

def Box.__enter__ := fun (self : Box) ↦ (42 : Int)

attribute [simp, taste_ingr] Box.__enter__

def Box.__exit__ := fun (self : Box) ↦ fun (exc_type : Unit) ↦ fun (exc : Unit) ↦ fun (tb : Unit) ↦ Bool.false

attribute [simp, taste_ingr] Box.__exit__

def Box.new : Box :=
  default

structure Box'rn where
  deriving Inhabited, Repr, BEq

instance : PastaLean.PyTruthy Box'rn where truthy _ := true

instance : PastaLean.PyBool Box'rn where pyBool _ := true

instance : PastaLean.PyTyped Box'rn where pyTypeOf _ := TypeInfer.PyType.cls "Box"

instance : Coe Box'rn (Option Box'rn) :=
  ⟨some⟩

def Box'rn.__enter__ := fun (self : Box'rn) ↦ (42 : Int)

def Box'rn.__exit__ := fun (self : Box'rn) ↦ fun (exc_type : Unit) ↦ fun (exc : Unit) ↦ fun (tb : Unit) ↦ Bool.false

def Box'rn.new : Box'rn :=
  default

def main' :=
  ((do
      let mut p'_with_mgr_1 := Box.new
      let mut x : Int := p'_with_mgr_1.__enter__
      try
        let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg x]
      catch caught =>
        throw caught
      finally
        do
          let _ := Box.__exit__ p'_with_mgr_1 () () ()
      let mut p'_with_mgr_3 := Box.new
      let mut y : Int := p'_with_mgr_3.__enter__
      try
        let mut p'_with_mgr_2 := Box.new
        let mut z : Int := p'_with_mgr_2.__enter__
        try
          let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg (y +ₚ z)]
        catch caught =>
          throw caught
        finally
          do
            let _ := Box.__exit__ p'_with_mgr_2 () () ()
      catch caught =>
        throw caught
      finally
        do
          let _ := Box.__exit__ p'_with_mgr_3 () () ()) :
    PastaLean.ProofMode.PyProofM _)

attribute [simp] main'

def main''rn :=
  ((do
      let mut p'_with_mgr_1 := Box'rn.new
      let mut x : Int := p'_with_mgr_1.__enter__
      try
        let _ ← pyPrintIO [pyPrintArg x]
      catch caught =>
        throw caught
      finally
        do
          let _ := Box'rn.__exit__ p'_with_mgr_1 () () ()
      let mut p'_with_mgr_3 := Box'rn.new
      let mut y : Int := p'_with_mgr_3.__enter__
      try
        let mut p'_with_mgr_2 := Box'rn.new
        let mut z : Int := p'_with_mgr_2.__enter__
        try
          let _ ← pyPrintIO [pyPrintArg (y +ₚ z)]
        catch caught =>
          throw caught
        finally
          do
            let _ := Box'rn.__exit__ p'_with_mgr_2 () () ()
      catch caught =>
        throw caught
      finally
        do
          let _ := Box'rn.__exit__ p'_with_mgr_3 () () ()) :
    PastaLean.PyExcept _)

def main : IO Unit := do
  let _ := main'
  pure ()

def main'rn : IO Unit := do
  let _ := main''rn
  pure ()

end PastaLean.User.Root
