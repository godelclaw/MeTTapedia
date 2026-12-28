import MettapediaFourColor.StraightPoleLeafTotal

/-!
# Euler forces a deficit in the pentagon payments
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Fintype W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c u : W}


open Port.Wheel Parallel Ternary

open Port.Dual.Moment Fin.NatCast

open EndCount

namespace LeafPay

def missed (G : SimpleGraph W) [G.LocallyFinite] :=
  ((Fives G).filter (fun p => ¬Clean G p)).card

def triangles (G : SimpleGraph W) [G.LocallyFinite] :=
  ((Fives G).filter (fun p => Clean G p ∧ Triangle G p)).card

/-- Curvature outside degree seven, measured positively. -/
def above (G : SimpleGraph W) [G.LocallyFinite] :=
  (LargeFaces G).card - sevenCount G + tallExtras G

def shortage (G : SimpleGraph W) [G.LocallyFinite] : Prop :=
  30 * missed G + 11 * triangles G < 30 * (12 + above G)

theorem lost (G : SimpleGraph W) [G.LocallyFinite] :
    (∑ p ∈ Fives G, credit G p) + (30 * missed G + 11 * triangles G) =
      30 * (Fives G).card := by
  have eq (p) : credit G p + ((if ¬Clean G p then 30 else 0) +
      (if Clean G p ∧ Triangle G p then 11 else 0)) = 30 := by
    by_cases c : Clean G p <;> by_cases t : Triangle G p <;> simp [credit,c,t]
  have sum := Finset.sum_congr (s₁ := Fives G) rfl fun p _ => eq p
  simp only [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,smul_eq_mul] at sum
  unfold missed triangles
  omega

include geo in
theorem deficit (h : Guards R) (quiet : QuietWings G) : ¬ shortage G := by
  have e := h.balance
  have f := tall_slots G
  have k : sevenCount G ≤ (LargeFaces G).card := Finset.card_filter_le _ _
  have s := lost G
  have t := capacity_total geo h quiet
  unfold shortage above
  omega

theorem thirty_two (contact : LowContact G) (few : triangles G ≤ 32) :
    shortage G := by
  have m : missed G = 0 := by
    unfold missed
    rw [Finset.card_eq_zero,Finset.filter_eq_empty_iff]
    intro p hp ne
    exact ne fun x => contact p x (Finset.mem_filter.mp hp).2
  unfold shortage
  omega

end LeafPay

end
end FourColor.Augment.Local.Straight.Surround
