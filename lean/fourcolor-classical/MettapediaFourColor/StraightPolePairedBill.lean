import MettapediaFourColor.StraightPolePairPayment

/-!
# Credit for disjoint pairs on every eligible rim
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

namespace Incidence

/-- Keep the improved bound wherever disjoint pairing applies. -/
def pairedBill (G : SimpleGraph W) [G.LocallyFinite] (a : W) :=
  if 9 ≤ G.degree a ∧ quietRim G a ∧ ¬forkAt G a then min (6 * G.degree a) (adjusted G a)
  else adjusted G a

def pairBudget (G : SimpleGraph W) [G.LocallyFinite] :=
  (∑ a ∈ LargeFaces G, pairedBill G a) < 6 * (Directions G).card + 72

variable (h : StripRules R)
include geo h

theorem pairedBill_bound (high : 7 ≤ G.degree a) :
    units G a + 36 ≤ pairedBill G a := by
  have prior := adjusted_bound geo h high
  unfold pairedBill
  split
  · rename_i safe
    exact le_min (pair_payment geo h safe.1 safe.2.1 safe.2.2) prior
  exact prior

theorem pairing_gap : ¬pairBudget G := by
  have total := unit_demand geo h.toLastRules
  have cost := Finset.sum_le_sum (s := LargeFaces G) fun a m =>
    pairedBill_bound geo h (a := a) (Finset.mem_filter.mp m).2
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul] at cost
  have := h.balance
  unfold pairBudget
  omega

end Incidence

end
end FourColor.Augment.Local.Straight.Surround
