import MettapediaFourColor.StraightPoleRimCredit

/-!
# A bound for every large centre without separation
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

/-- Upper bound on demand including the six units of curvature
for each of the six initial neighbours. Keep savings as well as losses. -/
def allowance (G : SimpleGraph W) [G.LocallyFinite] (a : W) : ℕ :=
  min (6 * G.degree a + 6 * shared G a)
    (min (3 * (G.degree a + (hinges G a).card) + 36)
      (4 * (G.degree a - (largeRim G a).card) + 36))

def funded (G : SimpleGraph W) [G.LocallyFinite] : Prop :=
  (∑ a ∈ LargeFaces G, allowance G a) < 6 * (Directions G).card + 72

variable (h : StripRules R)
include geo h

theorem two_estimates (high : 7 ≤ G.degree a) :
    units G a + 4 * arrivals G a ≤ 3 * (G.degree a + (hinges G a).card) ∧
    units G a + 2 * arrivals G a + ((rim_fives G a).card - (singles G a).card) +
      4 * (largeRim G a).card ≤ 4 * G.degree a := by
  obtain ⟨x,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := a)).mp (by omega)
  let d : G.Dart := ⟨(a,x),e⟩
  let n := G.degree a - 5
  have deg : G.degree a = n + 5 := (Nat.sub_add_cancel (by omega)).symm
  have first : (singles G a).card + 2 * arrivals G a + (rim_fives G a).card ≤
      G.degree a + (hinges G a).card := around_rim geo h d deg high
  have second : (singles G a).card + 2 * arrivals G a + 2 * (rim_fives G a).card +
      2 * (largeRim G a).card ≤ 2 * G.degree a := private_bill geo h d deg high
  have := (inc_bounds (G := G) a).1
  unfold units
  omega

theorem allowance_bound (high : 7 ≤ G.degree a) :
    units G a + 36 ≤ allowance G a := by
  obtain ⟨i,j⟩ := two_estimates geo h high
  exact le_min (shared_payment geo h high) (le_min (by omega) (by omega))

theorem not_funded : ¬funded G := by
  have total := unit_demand geo h.toLastRules
  have cost := Finset.sum_le_sum (s := LargeFaces G) fun a m =>
    allowance_bound geo h (a := a) (Finset.mem_filter.mp m).2
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul] at cost
  have := h.balance
  unfold funded
  omega

end Incidence

end
end FourColor.Augment.Local.Straight.Surround
