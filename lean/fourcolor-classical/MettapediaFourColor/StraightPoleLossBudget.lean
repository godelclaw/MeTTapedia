import MettapediaFourColor.StraightPoleEdgeLoss

/-!
# A universal incidence inequality for failed wheel repairs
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

variable {c d u : W}


theorem price_at (v : W) :
    (∑ z, pays G z v) + losses G v = 10 * G.degree v := by
  have eq : Finset.univ.filter (G.Adj v) = G.neighborFinset v := by ext; simp
  unfold pays losses
  rw [← Finset.sum_filter,eq,← Finset.sum_add_distrib]
  have same (z) (_ : z ∈ G.neighborFinset v) : slot G z + loss G z = 10 :=
    Nat.add_sub_of_le slot_le
  rw [Finset.sum_congr rfl same,Finset.sum_const,smul_eq_mul,card_neighborFinset_eq_degree]
  omega

include geo in
theorem loss_budget (cov : Covered G)
    (euler : (Fives G).card + 6 * (LargeFaces G).card = (Directions G).card + 12) :
    (∑ v ∈ LargeFaces G, losses G v) + 120 ≤ 60 * (LargeFaces G).card := by
  have charge := Finset.sum_le_sum (s := Finset.univ) fun z _ => meets_required geo cov z
  rw [required_total,Finset.sum_comm] at charge
  have bill := Finset.sum_congr (s₁ := LargeFaces G) rfl fun v _ => price_at (G := G) v
  have places : (Directions G).card = ∑ p ∈ LargeFaces G, G.degree p := by
    rw [Directions,Finset.card_sigma]
    exact Finset.sum_congr rfl fun p _ => card_neighborFinset_eq_degree G p
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← places] at bill
  omega

end
end FourColor.Augment.Local.Straight.Surround
