import MettapediaFourColor.StraightPoleFundedMap

/-!
# Two geometric tests for the total cost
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

def supported (G : SimpleGraph W) [G.LocallyFinite] (a : W) : Prop :=
  SoloAt G a ∨ (G.degree a ≤ 8 ∧ ¬Touch G a) ∨ (rim_fives G a).card + 7 ≤ G.degree a ∨
    12 + (hinges G a).card ≤ G.degree a ∨ 18 ≤ G.degree a + 2 * (largeRim G a).card

omit [Fintype W] in
theorem supported_le (ok : supported G a) : allowance G a ≤ 6 * G.degree a := by
  unfold allowance
  rcases ok with solo|small|few|hex|big
  · rw [shared,ite_eq_left solo]
    omega
  · unfold shared exposed
    rw [ite_eq_left small]
    split <;> omega
  · unfold shared exposed
    split_ifs <;> omega
  · omega
  have sub : (largeRim G a).card ≤ G.degree a :=
    (Finset.card_filter_le _ _).trans_eq (card_neighborFinset_eq_degree G a)
  omega

theorem funded_of_supported (ok : ∀ a, 7 ≤ G.degree a → supported G a) : funded G := by
  have cost := Finset.sum_le_sum (s := LargeFaces G) fun a m =>
    supported_le (ok a (Finset.mem_filter.mp m).2)
  rw [← Finset.mul_sum,← degree_sum] at cost
  unfold funded
  omega

/-- Count a large edge once at each end. -/
def largeEnds (G : SimpleGraph W) [G.LocallyFinite] :=
  ∑ a ∈ LargeFaces G, (largeRim G a).card

theorem funded_of_edges (many :
    18 * (LargeFaces G).card < (Directions G).card + 2 * largeEnds G + 36) :
    funded G := by
  have d (a : W) (_ : a ∈ LargeFaces G) :
      allowance G a + 4 * (largeRim G a).card ≤ 4 * G.degree a + 36 := by
    have sub : (largeRim G a).card ≤ G.degree a :=
      (Finset.card_filter_le _ _).trans_eq (card_neighborFinset_eq_degree G a)
    unfold allowance
    omega
  have cost := Finset.sum_le_sum d
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,
    ← Finset.mul_sum,← Finset.mul_sum,← degree_sum] at cost
  unfold funded
  unfold largeEnds at many
  omega

end Incidence

end
end FourColor.Augment.Local.Straight.Surround
