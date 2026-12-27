import MettapediaFourColor.LocalPortLevelingSum

/-!
# Signed readings of the two banks
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Leveling
open Zigzag Rails

def sideBit (a b x : Colour) (s : Bool) : F2 :=
  if x = (if s then a else b) then 0 else 1

def leanTo (a b x : Colour) (s : Bool) (t : F2) : Colour :=
  if x = a ∨ x = b then
    if t = 0 then (if s then a else b) else (if s then b else a)
  else x

theorem flip (a b x : Colour) (s : Bool) (t : F2) (u : x = a ∨ x = b) :
    shade x + liftBit (shade a + shade b) (t + sideBit a b x s) =
      shade (leanTo a b x s t) :=
  (show ∀ p q y : Colour, ∀ v : Bool, ∀ z : F2, y = p ∨ y = q →
    shade y + liftBit (shade p + shade q) (z + sideBit p q y v) =
      shade (leanTo p q y v z) by decide +kernel) a b x s t u

variable {V I : Type} {G : SimpleGraph V} {C : Frame G I}
  {f : Sym2 V → Ink} {a b : Colour} {w : Rails.Word I}
  {t : Rails.Port I → F2}

def before (a b : Colour) (w : Rails.Word I) (i : Rails.Port I) : F2 :=
  sideBit a b (w i) i.1

def after (a b : Colour) (w : Rails.Word I) (t : Rails.Port I → F2) : Rails.Word I :=
  fun i => leanTo a b (w i) i.1 (t i)

def change (a b : Colour) (w : Rails.Word I) (t : Rails.Port I → F2)
    (i : Rails.Port I) : Ink :=
  liftBit (shade a + shade b) (t i + before a b w i)

theorem read_change [DecidableEq I] {U : Finset (Rails.Port I)}
    (all : ∀ i, i ∈ U ↔ InPair a b w i) (r : Shows C f w)
    (p : Rails.Port I → Sym2 V → Ink)
    (edge : ∀ i j, p i s(C.src j, C.dst j) = if j = i then change a b w t i else 0) :
    Shows C (f + ∑ i ∈ U, p i) (after a b w t) := by
  intro j
  simp only [Pi.add_apply,Finset.sum_apply,edge,r j,Finset.sum_ite_eq]
  by_cases z : InPair a b w j
  · rw [ite_eq_left ((all j).mpr z)]
    exact flip _ _ _ _ _ z
  rw [ite_eq_right (mt (all j).mp z)]
  simp [after,leanTo,(show ¬(w j = a ∨ w j = b) from z)]

end Leveling

end
end FourColor.Augment.Local.Port.Height
