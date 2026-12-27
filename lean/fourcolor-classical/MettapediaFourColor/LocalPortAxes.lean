import MettapediaFourColor.LocalPortMomentShort

/-!
# Two axes on a hexagon and the cost of reaching either
-/
namespace FourColor.Augment.Local.Port.Dual.Moment
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Axes

abbrev Axis (w : Word 6) (i : Fin 6) :=
  w (i+1) = w (i+5) ∧ w (i+2) = w (i+4)

abbrev Done (w : Word 6) := ¬Full w ∨ Axis w 0 ∨ Axis w 1

abbrev Last (w : Word 6) :=
  (w 0 = w 2 ∧ w 2 = w 4) ∨ (w 1 = w 3 ∧ w 3 = w 5) ∨
    (w 0 = w 3 ∧ w 1 = w 4)

abbrev First (w : Word 6) :=
  (w 2 = w 5 ∧ (w 0 = w 3 ∨ w 1 = w 4)) ∨
    ∃ i : Fin 6, w i = w (i+2) ∧ w (i+1) = w (i+3)

def cost (w : Word 6) : ℕ :=
  if Done w then 0 else if Last w then 3 else if First w then 1 else 2

theorem bound (w : Word 6) : cost w ≤ 3 := by
  unfold cost
  split_ifs <;> decide

theorem zero (w : Word 6) : cost w = 0 ↔ Done w := by
  unfold cost
  split_ifs <;> simp_all

abbrev Touch (w : Word 6) (a : Ink) (i j r k : Fin 6) :=
  (between i j r ↔ between i j k) ∧ bit a (w k) = bit a (w r)

/-- All sites on the same side in the same colour pair as the root
are the root itself or one of its two immediate neighbours. -/
abbrev Short (w : Word 6) (a : Ink) (i j r : Fin 6) :=
  ∀ k : Fin 6, Touch w a i j r k → k = r ∨ k = r+1 ∨ k+1 = r

def change (w : Word 6) (a : Ink) (i j r : Fin 6) : Word 6 :=
  fun k => if Touch w a i j r k then w k + a else w k

abbrev Rule (w : Word 6) (a : Ink) (i : Fin 6) :=
  a ≠ 0 ∧ Turn w a i ∧ ∀ j : Fin 6, j ≠ i → Turn w a j →
    ∃ r : Fin 6, Short w a i j r ∧ cost (change w a i j r) < cost w

/-- Only twenty palette patterns use all four colours on a proper rim.
Two already have the requested reflection. -/
theorem named :
    ∀ x y z t : Ink, let w : Word 6 := ![0,(0,1),x,y,z,t]
    Proper w → Full w → ¬Done w → ∃ a : Ink, ∃ i : Fin 6, Rule w a i := by
  decide +kernel

end Axes

end
end FourColor.Augment.Local.Port.Dual.Moment
