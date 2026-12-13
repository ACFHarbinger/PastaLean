import PastaLean
import Libraries
import Std.Tactic.Do

open PastaLean
open Libraries
open Libraries.datetime
open Std.Do

set_option linter.all false

set_option maxHeartbeats 200000

namespace PastaLean.User.Root

-- A lambda whose body raises is an action: calling it awaits and the exception propagates.
def boom : PastaLean.ProofMode.PyProofM Unit := do
  throw (PastaLean.PyException.Raise "ValueError" (ToString.toString "nope"))

attribute [simp] boom

def boom'rn : PastaLean.PyExcept Unit := do
  throw (PastaLean.PyException.Raise "ValueError" (ToString.toString "nope"))

def main' : PastaLean.ProofMode.PyProofM Unit := do
  let mut f := fun () ↦
    ((do
        let __r ← boom
        return __r) :
      PastaLean.ProofMode.PyProofM _)
  try
    let _ ← f ()
    let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg "no"]
  catch caught =>
    if PastaLean.pyExcIsA caught "ValueError" then 
      let e := caught
      let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg "caught", pyPrintArg e]
    else
      throw caught
  let mut g := fun () ↦
    ((do
        let __r ← timedelta.new (days := (10 : Int) ^ₚ (9 : Int))
        return __r) :
      PastaLean.ProofMode.PyProofM _)
  try
    let _ ← g ()
    let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg "no-td"]
  catch caught =>
    if PastaLean.pyExcIsA caught "OverflowError" then 
      let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg "overflow"]
    else
      throw caught
  try
    let _ ←
      (fun () ↦
            ((do
                let __r ← boom
                return __r) :
              PastaLean.ProofMode.PyProofM _))
          ()
    let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg "no-inline"]
  catch caught =>
    if PastaLean.pyExcIsA caught "ValueError" then 
      let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg "inline"]
    else
      throw caught

attribute [simp] main'

def main''rn : PastaLean.PyExcept Unit := do
  let mut f := fun () ↦
    ((do
        let __r ← boom'rn
        return __r) :
      PastaLean.PyExcept _)
  try
    let _ ← f ()
    let _ ← pyPrintIO [pyPrintArg "no"]
  catch caught =>
    if PastaLean.pyExcIsA caught "ValueError" then 
      let e := caught
      let _ ← pyPrintIO [pyPrintArg "caught", pyPrintArg e]
    else
      throw caught
  let mut g := fun () ↦
    ((do
        let __r ← timedelta'rn.new (days := (10 : Int) ^ₚ (9 : Int))
        return __r) :
      PastaLean.PyExcept _)
  try
    let _ ← g ()
    let _ ← pyPrintIO [pyPrintArg "no-td"]
  catch caught =>
    if PastaLean.pyExcIsA caught "OverflowError" then 
      let _ ← pyPrintIO [pyPrintArg "overflow"]
    else
      throw caught
  try
    let _ ←
      (fun () ↦
            ((do
                let __r ← boom'rn
                return __r) :
              PastaLean.PyExcept _))
          ()
    let _ ← pyPrintIO [pyPrintArg "no-inline"]
  catch caught =>
    if PastaLean.pyExcIsA caught "ValueError" then 
      let _ ← pyPrintIO [pyPrintArg "inline"]
    else
      throw caught

def main : IO Unit := do
  let inputText ← IO.getStdin >>= fun h => h.readToEnd
  let inputStream : PastaLean.ProofMode.IOStream := PastaLean.ProofMode.IOStream.ofText inputText
  let initState : PastaLean.ProofMode.IOState := { input := inputStream, output := [] }
  let (result, finalState) :=
    (((do
          let _ ← main'
          pure ()) :
        PastaLean.ProofMode.PyProofM Unit))
      initState
  let outputLines := finalState.output
  for line in outputLines do
    IO.print line
  match result with
  | .ok _ =>
    pure ()
  | .error err =>
    throw (IO.userError (toString err))

def main'rn : IO Unit := do
  let result ←
    (((do
            let _ ← main''rn
            pure ()) :
          PastaLean.PyExcept Unit)).run
  match result with
  | .ok _ =>
    pure ()
  | .error err =>
    throw (IO.userError (toString err))

end PastaLean.User.Root
