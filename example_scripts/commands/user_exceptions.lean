import PastaLean
import Libraries
import Std.Tactic.Do

open PastaLean
open Libraries
open Std.Do

set_option linter.all false

set_option maxHeartbeats 200000

namespace PastaLean.User.Root

-- User exception classes participate in `except` matching (`class MyError(ValueError)`).
def boom : String → PastaLean.ProofMode.PyProofM Unit := fun (kind : String) ↦ do
  if h_1 : kind = "mine" then 
    throw (PastaLean.PyException.Raise "MyError" (ToString.toString "mine"))
  if h_2 : kind = "worse" then 
    throw (PastaLean.PyException.Raise "Worse" (ToString.toString "worse"))
  throw (PastaLean.PyException.Raise "TypeError" (ToString.toString "other"))

attribute [simp] boom

def boom'rn : String → PastaLean.PyExcept Unit := fun (kind : String) ↦ do
  if h_1 : kind == "mine" then 
    throw (PastaLean.PyException.Raise "MyError" (ToString.toString "mine"))
  if h_2 : kind == "worse" then 
    throw (PastaLean.PyException.Raise "Worse" (ToString.toString "worse"))
  throw (PastaLean.PyException.Raise "TypeError" (ToString.toString "other"))

def catch_value : String → PastaLean.ProofMode.PyProofM String := fun (kind : String) ↦ do
  try
    let _ ← boom kind
  catch caught =>
    if PastaLean.pyExcIsA caught "ValueError" [("MyError", "ValueError"), ("Worse", "MyError")] then 
      let e := caught
      let p'_ret_1 := s! "value:{e}"
      return p'_ret_1
    else
      if PastaLean.pyExcIsA caught "TypeError" [("MyError", "ValueError"), ("Worse", "MyError")] then 
        let e := caught
        let p'_ret_2 := s! "type:{e}"
        return p'_ret_2
      else
        throw caught
  return "none"

attribute [simp] catch_value

def catch_value'rn : String → PastaLean.PyExcept String := fun (kind : String) ↦ do
  try
    let _ ← boom'rn kind
  catch caught =>
    if PastaLean.pyExcIsA caught "ValueError" [("MyError", "ValueError"), ("Worse", "MyError")] then 
      let e := caught
      let p'_ret_1 := s! "value:{e}"
      return p'_ret_1
    else
      if PastaLean.pyExcIsA caught "TypeError" [("MyError", "ValueError"), ("Worse", "MyError")] then 
        let e := caught
        let p'_ret_2 := s! "type:{e}"
        return p'_ret_2
      else
        throw caught
  return "none"

def catch_mine : String → PastaLean.ProofMode.PyProofM String := fun (kind : String) ↦ do
  try
    let _ ← boom kind
  catch caught =>
    if PastaLean.pyExcIsA caught "MyError" [("MyError", "ValueError"), ("Worse", "MyError")] then 
      let e := caught
      let p'_ret_1 := s! "mine:{e}"
      return p'_ret_1
    else
      if Bool.true then 
        let e := caught
        let p'_ret_2 := s! "other:{e}"
        return p'_ret_2
      else
        throw caught
  return default

attribute [simp] catch_mine

def catch_mine'rn : String → PastaLean.PyExcept String := fun (kind : String) ↦ do
  try
    let _ ← boom'rn kind
  catch caught =>
    if PastaLean.pyExcIsA caught "MyError" [("MyError", "ValueError"), ("Worse", "MyError")] then 
      let e := caught
      let p'_ret_1 := s! "mine:{e}"
      return p'_ret_1
    else
      if Bool.true then 
        let e := caught
        let p'_ret_2 := s! "other:{e}"
        return p'_ret_2
      else
        throw caught
  return default

def main' : PastaLean.ProofMode.PyProofM Unit := do
  let _ ←
    ((do
          let p'_arg0 ← catch_value "mine"
          let p'_arg1 ← catch_value "worse"
          let p'_arg2 ← catch_value "type"
          let __py_result ←
            PastaLean.ProofMode.pyPrintProof [pyPrintArg p'_arg0, pyPrintArg p'_arg1, pyPrintArg p'_arg2]
          return __py_result) :
        PastaLean.ProofMode.PyProofM _)
  let _ ←
    ((do
          let p'_arg0 ← catch_mine "mine"
          let p'_arg1 ← catch_mine "worse"
          let p'_arg2 ← catch_mine "type"
          let __py_result ←
            PastaLean.ProofMode.pyPrintProof [pyPrintArg p'_arg0, pyPrintArg p'_arg1, pyPrintArg p'_arg2]
          return __py_result) :
        PastaLean.ProofMode.PyProofM _)

attribute [simp] main'

def main''rn : PastaLean.PyExcept Unit := do
  let _ ←
    ((do
          let p'_arg0 ← catch_value'rn "mine"
          let p'_arg1 ← catch_value'rn "worse"
          let p'_arg2 ← catch_value'rn "type"
          let __py_result ← pyPrintIO [pyPrintArg p'_arg0, pyPrintArg p'_arg1, pyPrintArg p'_arg2]
          return __py_result) :
        PastaLean.PyExcept _)
  let _ ←
    ((do
          let p'_arg0 ← catch_mine'rn "mine"
          let p'_arg1 ← catch_mine'rn "worse"
          let p'_arg2 ← catch_mine'rn "type"
          let __py_result ← pyPrintIO [pyPrintArg p'_arg0, pyPrintArg p'_arg1, pyPrintArg p'_arg2]
          return __py_result) :
        PastaLean.PyExcept _)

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
