import PastaLean
import Libraries
import Std.Tactic.Do

open PastaLean
open Libraries
open Std.Do

set_option linter.all false

set_option maxHeartbeats 800000

namespace PastaLean.User.Root

noncomputable def sq := fun (x : Real) ↦ Libraries.math.pyMathSqrtR x

attribute [simp] sq

@[taste_ingr]
theorem sq_correct : ∀ (x : Real), x ≥ (0.0 : Rat) → sq x *ₚ sq x = x := by intros; simp_all (config := { zetaDelta := true }) [taste_ingr]

def sq'rn := fun (x : Float) ↦ (show Float from Libraries.math.pyMathSqrt x)

def identity_fixes_point := fun (x : Rat) ↦ fun (y : Rat) ↦
  let h :=
    [(1.0 : Rat), (0.0 : Rat), (0.0 : Rat), (0.0 : Rat), (1.0 : Rat), (0.0 : Rat), (0.0 : Rat), (0.0 : Rat),
      (1.0 : Rat)]
  let rx := h⦋(0 : Int)⦌ *ₚ x +ₚ h⦋(1 : Int)⦌ *ₚ y +ₚ h⦋(2 : Int)⦌
  let ry := h⦋(3 : Int)⦌ *ₚ x +ₚ h⦋(4 : Int)⦌ *ₚ y +ₚ h⦋(5 : Int)⦌
  let w := h⦋(6 : Int)⦌ *ₚ x +ₚ h⦋(7 : Int)⦌ *ₚ y +ₚ h⦋(8 : Int)⦌
  (rx /ₚ w, ry /ₚ w)

attribute [simp] identity_fixes_point

@[taste_ingr]
theorem identity_fixes_point_correct :
    ∀ (x : Rat),
      ∀ (y : Rat),
        let h :=
          [(1.0 : Rat), (0.0 : Rat), (0.0 : Rat), (0.0 : Rat), (1.0 : Rat), (0.0 : Rat), (0.0 : Rat), (0.0 : Rat),
            (1.0 : Rat)]
        let rx := h⦋(0 : Int)⦌ *ₚ x +ₚ h⦋(1 : Int)⦌ *ₚ y +ₚ h⦋(2 : Int)⦌
        let ry := h⦋(3 : Int)⦌ *ₚ x +ₚ h⦋(4 : Int)⦌ *ₚ y +ₚ h⦋(5 : Int)⦌
        let w := h⦋(6 : Int)⦌ *ₚ x +ₚ h⦋(7 : Int)⦌ *ₚ y +ₚ h⦋(8 : Int)⦌
        (identity_fixes_point x y)⦋(0 : Int)⦌ = x ∧ (identity_fixes_point x y)⦋(1 : Int)⦌ = y :=
  by intros; simp_all (config := { zetaDelta := true }) [taste_ingr]; norm_num

def identity_fixes_point'rn := fun (x : Float) ↦ fun (y : Float) ↦
  let h :=
    #[(1.0 : Float), (0.0 : Float), (0.0 : Float), (0.0 : Float), (1.0 : Float), (0.0 : Float), (0.0 : Float),
      (0.0 : Float), (1.0 : Float)]
  let rx := h⦋(0 : Int)⦌ *ₚ x +ₚ h⦋(1 : Int)⦌ *ₚ y +ₚ h⦋(2 : Int)⦌
  let ry := h⦋(3 : Int)⦌ *ₚ x +ₚ h⦋(4 : Int)⦌ *ₚ y +ₚ h⦋(5 : Int)⦌
  let w := h⦋(6 : Int)⦌ *ₚ x +ₚ h⦋(7 : Int)⦌ *ₚ y +ₚ h⦋(8 : Int)⦌
  (PastaLean.pyTrueDiv rx w, PastaLean.pyTrueDiv ry w)

def compose_then_apply := fun (x : Rat) ↦ fun (y : Rat) ↦
  let a :=
    [(2.0 : Rat), (0.0 : Rat), (1.0 : Rat), (0.0 : Rat), (3.0 : Rat), (0.0 : Rat), (0.0 : Rat), (0.0 : Rat),
      (1.0 : Rat)]
  ((a⦋(0 : Int)⦌ *ₚ x +ₚ a⦋(2 : Int)⦌) /ₚ a⦋(8 : Int)⦌, (a⦋(4 : Int)⦌ *ₚ y +ₚ a⦋(5 : Int)⦌) /ₚ a⦋(8 : Int)⦌)

attribute [simp] compose_then_apply

@[taste_ingr]
theorem compose_then_apply_correct :
    ∀ (x : Rat),
      ∀ (y : Rat),
        let a :=
          [(2.0 : Rat), (0.0 : Rat), (1.0 : Rat), (0.0 : Rat), (3.0 : Rat), (0.0 : Rat), (0.0 : Rat), (0.0 : Rat),
            (1.0 : Rat)]
        (compose_then_apply x y)⦋(0 : Int)⦌ = (2.0 : Rat) *ₚ x +ₚ (1.0 : Rat) ∧
          (compose_then_apply x y)⦋(1 : Int)⦌ = (3.0 : Rat) *ₚ y :=
  by intros; simp_all (config := { zetaDelta := true }) [taste_ingr]; norm_num

def compose_then_apply'rn := fun (x : Float) ↦ fun (y : Float) ↦
  let a :=
    #[(2.0 : Float), (0.0 : Float), (1.0 : Float), (0.0 : Float), (3.0 : Float), (0.0 : Float), (0.0 : Float),
      (0.0 : Float), (1.0 : Float)]
  (PastaLean.pyTrueDiv (a⦋(0 : Int)⦌ *ₚ x +ₚ a⦋(2 : Int)⦌) a⦋(8 : Int)⦌,
    PastaLean.pyTrueDiv (a⦋(4 : Int)⦌ *ₚ y +ₚ a⦋(5 : Int)⦌) a⦋(8 : Int)⦌)

def lu_reconstruct := fun (a : List (List Rat)) ↦
  let t := Libraries.scipy.pyScipyLinalgLu a
  Libraries.numpy.pyNumpyMatmul (Libraries.numpy.pyNumpyMatmul (Prod.fst t) (Prod.fst (Prod.snd t)))
    (Prod.snd (Prod.snd t))

attribute [simp] lu_reconstruct

@[taste_ingr]
theorem lu_reconstruct_correct :
    ∀ (a : List (List Rat)),
      let t := Libraries.scipy.pyScipyLinalgLu a
      (∀ row ∈ PastaLean.pyIter a, PastaLean.pyLen row = PastaLean.pyLen a) → lu_reconstruct a = a :=
  by intros; simp_all (config := { zetaDelta := true }) [taste_ingr]; grind

def lu_reconstruct'rn := fun (a : List (List Float)) ↦
  let t := Libraries.scipy.pyScipyLinalgLu a
  Libraries.numpy.pyNumpyMatmul (Libraries.numpy.pyNumpyMatmul (Prod.fst t) (Prod.fst (Prod.snd t)))
    (Prod.snd (Prod.snd t))

end PastaLean.User.Root
