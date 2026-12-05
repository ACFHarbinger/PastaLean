import PastaLean
import Libraries
import Std.Tactic.Do

open PastaLean
open Libraries
open Std.Do

set_option linter.all false

set_option maxHeartbeats 800000

namespace PastaLean.User.Root

-- Three nested `range` loops. Each carries the length of the list it builds, including the
-- innermost accumulator that has no `Invariant` of its own (mvcgen still needs a bullet).
def matmul3 := fun (a : List (List Rat)) ↦ fun (b : List (List Rat)) ↦
  (do
    let mut out := ([] : List (List Rat))
    for i in (PastaLean.pyRange (3 : Int)) do
      let _ := Libraries.passta.pyPassInvariant (PastaLean.pyLen out == i)
      let mut row := ([] : List Rat)
      for j in (PastaLean.pyRange (3 : Int)) do
        let _ := Libraries.passta.pyPassInvariant (PastaLean.pyLen row == j)
        let mut s := (0.0 : Rat)
        for k in (PastaLean.pyRange (3 : Int)) do
          s := s +ₚ a⦋i⦌⦋k⦌ *ₚ b⦋k⦌⦋j⦌
        row := PastaLean.pyAppend row s
      out := PastaLean.pyAppend out row
    return out : Id _)

@[spec]
theorem matmul3_spec :
    ⦃⌜((PastaLean.pyLen a = (3 : Int) ∧ PastaLean.pyLen b = (3 : Int)) ∧
            ∀ r ∈ PastaLean.pyIter a, PastaLean.pyLen r = (3 : Int)) ∧
          ∀ r ∈ PastaLean.pyIter b, PastaLean.pyLen r = (3 : Int)⌝⦄
      matmul3 a b ⦃⇓out => ⌜PastaLean.pyLen out = (3 : Int)⌝⦄ :=
  by
  try
    mvcgen [matmul3, PastaLean.pyRange_forIn, PastaLean.pyRange_forIn_start] invariants
    · ⇓⟨cur, out⟩ =>
      ⌜let i := (cur.prefix.length : Int);
        PastaLean.pyLen out = i⌝
    · ⇓⟨cur, row⟩ =>
      ⌜let j := (cur.prefix.length : Int);
        PastaLean.pyLen row = j⌝
    · ⇓⟨cur, s⟩ => ⌜True⌝
  simp_all (config := { zetaDelta := true }) [taste_ingr]; simp_all (config := { zetaDelta := true }) [taste_ingr]

theorem matmul3_correct :
    ∀ (a : List (List Rat)),
      ∀ (b : List (List Rat)),
        (((PastaLean.pyLen a = (3 : Int) ∧ PastaLean.pyLen b = (3 : Int)) ∧
              ∀ r ∈ PastaLean.pyIter a, PastaLean.pyLen r = (3 : Int)) ∧
            ∀ r ∈ PastaLean.pyIter b, PastaLean.pyLen r = (3 : Int)) →
          let out := (matmul3 a b).run;
          PastaLean.pyLen out = (3 : Int) :=
  by
  intro a b hpre
  exact matmul3_spec hpre

def matmul3'rn := fun (a : List (List Float)) ↦ fun (b : List (List Float)) ↦
  Id.run
    (do
      let _ := Libraries.passta.pyPassRequires (PastaLean.pyLen a == (3 : Int))
      let _ := Libraries.passta.pyPassRequires (PastaLean.pyLen b == (3 : Int))
      let _ :=
        Libraries.passta.pyPassRequires
          (PastaLean.pyAll ((PastaLean.pyIter a).map fun (r : List Float) => PastaLean.pyLen r == (3 : Int)))
      let _ :=
        Libraries.passta.pyPassRequires
          (PastaLean.pyAll ((PastaLean.pyIter b).map fun (r : List Float) => PastaLean.pyLen r == (3 : Int)))
      let mut out := ([] : List (List Float))
      for i in (PastaLean.pyRange (3 : Int)) do
        let _ := Libraries.passta.pyPassInvariant (PastaLean.pyLen out == i)
        let mut row := ([] : List Float)
        for j in (PastaLean.pyRange (3 : Int)) do
          let _ := Libraries.passta.pyPassInvariant (PastaLean.pyLen row == j)
          let mut s := (0.0 : Float)
          for k in (PastaLean.pyRange (3 : Int)) do
            s := s +ₚ a⦋i⦌⦋k⦌ *ₚ b⦋k⦌⦋j⦌
          row := PastaLean.pyAppend row s
        out := PastaLean.pyAppend out row
      return out)

end PastaLean.User.Root
