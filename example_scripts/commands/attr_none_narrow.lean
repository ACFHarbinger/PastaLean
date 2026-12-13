import PastaLean
import Libraries
import Std.Tactic.Do

open PastaLean
open Libraries
open Std.Do

set_option linter.all false

set_option maxHeartbeats 200000

namespace PastaLean.User.Root

-- `if self._tz is not None: self._tz.f()` — method call on an Optional attribute, without a local.
structure TZ where
  _label : String
  deriving Inhabited, Repr, BEq

instance : PastaLean.PyTruthy TZ where truthy _ := true

instance : PastaLean.PyBool TZ where pyBool _ := true

instance : PastaLean.PyTyped TZ where pyTypeOf _ := TypeInfer.PyType.cls "TZ"

instance : Coe TZ (Option TZ) :=
  ⟨some⟩

def TZ.new : String → TZ := fun (label : String) ↦ ({ _label := label } : TZ)

def TZ.label := fun (self : TZ) ↦ self._label

attribute [simp, taste_ingr] TZ.label

structure TZ'rn where
  _label : String
  deriving Inhabited, Repr, BEq

instance : PastaLean.PyTruthy TZ'rn where truthy _ := true

instance : PastaLean.PyBool TZ'rn where pyBool _ := true

instance : PastaLean.PyTyped TZ'rn where pyTypeOf _ := TypeInfer.PyType.cls "TZ"

instance : Coe TZ'rn (Option TZ'rn) :=
  ⟨some⟩

def TZ'rn.new : String → TZ'rn := fun (label : String) ↦ ({ _label := label } : TZ'rn)

def TZ'rn.label := fun (self : TZ'rn) ↦ self._label

structure Clock where
  _tz : Option TZ
  deriving Inhabited, Repr, BEq

instance : PastaLean.PyTruthy Clock where truthy _ := true

instance : PastaLean.PyBool Clock where pyBool _ := true

instance : PastaLean.PyTyped Clock where pyTypeOf _ := TypeInfer.PyType.cls "Clock"

instance : Coe Clock (Option Clock) :=
  ⟨some⟩

def Clock.new (tz : Option TZ := Option.none) : Clock :=
  ({ _tz := tz } : Clock)

def Clock.name := fun (self : Clock) ↦
  if !PastaLean.pyIsNone self._tz then (((self._tz).getD default)).label else "naive"

attribute [simp, taste_ingr] Clock.name

structure Clock'rn where
  _tz : Option TZ'rn
  deriving Inhabited, Repr, BEq

instance : PastaLean.PyTruthy Clock'rn where truthy _ := true

instance : PastaLean.PyBool Clock'rn where pyBool _ := true

instance : PastaLean.PyTyped Clock'rn where pyTypeOf _ := TypeInfer.PyType.cls "Clock"

instance : Coe Clock'rn (Option Clock'rn) :=
  ⟨some⟩

def Clock'rn.new (tz : Option TZ'rn := Option.none) : Clock'rn :=
  ({ _tz := tz } : Clock'rn)

def Clock'rn.name := fun (self : Clock'rn) ↦
  if !PastaLean.pyIsNone self._tz then (((self._tz).getD default)).label else "naive"

def main' :=
  ((do
      let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg (Clock.new).name]
      let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg (Clock.new (TZ.new "UTC")).name]) :
    PastaLean.ProofMode.PyProofM _)

attribute [simp] main'

def main''rn :=
  ((do
      let _ ← pyPrintIO [pyPrintArg (Clock'rn.new).name]
      let _ ← pyPrintIO [pyPrintArg (Clock'rn.new (TZ'rn.new "UTC")).name]) :
    IO _)

def main : IO Unit := do
  let _ := main'
  pure ()

def main'rn : IO Unit := do
  let _ := main''rn
  pure ()

end PastaLean.User.Root
