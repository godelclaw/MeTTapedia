import MettapediaFourColor.StraightPoleTrimPayment

/-!
# Only the remaining overlaps need a positive allowance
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

/-- The extra cost after trimming. Keep the signed saving at every site. -/
def adjusted (G : SimpleGraph W) [G.LocallyFinite] (a : W) :=
  if 9 ≤ G.degree a ∧ clearRim G a then min (6 * G.degree a) (allowance G a)
  else allowance G a

def enough (G : SimpleGraph W) [G.LocallyFinite] :=
  (∑ a ∈ LargeFaces G, adjusted G a) < 6 * (Directions G).card + 72

variable (h : StripRules R)
include geo h

theorem adjusted_bound (high : 7 ≤ G.degree a) :
    units G a + 36 ≤ adjusted G a := by
  have prior := allowance_bound geo h high
  unfold adjusted
  split
  · rename_i safe
    exact le_min (trim_payment geo h safe.1 safe.2) prior
  exact prior

theorem gap : ¬enough G := by
  have total := unit_demand geo h.toLastRules
  have cost := Finset.sum_le_sum (s := LargeFaces G) fun a m =>
    adjusted_bound geo h (a := a) (Finset.mem_filter.mp m).2
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul] at cost
  have := h.balance
  unfold enough
  omega

end Incidence

end
end FourColor.Augment.Local.Straight.Surround
