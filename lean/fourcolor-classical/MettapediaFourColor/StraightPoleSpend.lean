import MettapediaFourColor.StraightPoleLossRim

/-!
# Truncate each payment at the actual demand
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


def spend (G : SimpleGraph W) [G.LocallyFinite] (z : W) :=
  min (slot G z) (required G z)

def save (G : SimpleGraph W) [G.LocallyFinite] (z : W) :=
  10 - spend G z

def saved (G : SimpleGraph W) [G.LocallyFinite] (v : W) :=
  ∑ z ∈ G.neighborFinset v, save G z

theorem loss_le_save : loss G z ≤ save G z :=
  Nat.sub_le_sub_left (min_le_left _ _) 10

theorem spent (v : W) :
    (∑ z, if G.Adj v z then spend G z else 0) + saved G v = 10 * G.degree v := by
  have eq : Finset.univ.filter (G.Adj v) = G.neighborFinset v := by ext; simp
  unfold saved
  rw [← Finset.sum_filter,eq,← Finset.sum_add_distrib]
  have same (z) (_ : z ∈ G.neighborFinset v) : spend G z + save G z = 10 :=
    Nat.add_sub_of_le (le_trans (min_le_left _ _) slot_le)
  rw [Finset.sum_congr rfl same,Finset.sum_const,smul_eq_mul,card_neighborFinset_eq_degree]
  omega

include geo in
theorem enough (cov : Covered G) (z : W) :
    required G z ≤ ∑ v ∈ LargeFaces G, if G.Adj v z then spend G z else 0 := by
  have h := meets_required geo cov z
  by_cases small : slot G z ≤ required G z
  · simpa only [spend,min_eq_left small,pays] using h
  by_cases t : Touch G z
  · obtain ⟨a,e,d⟩ := t
    have le := Finset.single_le_sum
      (f := fun v => if G.Adj v z then spend G z else 0) (fun _ _ => Nat.zero_le _)
      (show a ∈ LargeFaces G from Finset.mem_filter.mpr ⟨Finset.mem_univ _,d⟩)
    exact le_trans (by simp [e.symm,spend,min_eq_right (not_le.mp small).le]) le
  have zero : ∀ a ∈ LargeFaces G, pays G z a = 0 := by
    intro a m
    have na : ¬G.Adj a z := fun e => t ⟨a,e.symm,(Finset.mem_filter.mp m).2⟩
    simp [pays,na]
  rw [Finset.sum_eq_zero zero] at h
  exact h.trans (Nat.zero_le _)

include geo in
theorem save_budget (cov : Covered G)
    (euler : (Fives G).card + 6 * (LargeFaces G).card = (Directions G).card + 12) :
    (∑ v ∈ LargeFaces G, saved G v) + 120 ≤ 60 * (LargeFaces G).card := by
  have charge := Finset.sum_le_sum (s := Finset.univ) fun z _ => enough geo cov z
  rw [required_total,Finset.sum_comm] at charge
  have bill := Finset.sum_congr (s₁ := LargeFaces G) rfl fun v _ => spent (G := G) v
  have places : (Directions G).card = ∑ p ∈ LargeFaces G, G.degree p := by
    rw [Directions,Finset.card_sigma]
    exact Finset.sum_congr rfl fun p _ => card_neighborFinset_eq_degree G p
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← places] at bill
  omega

end
end FourColor.Augment.Local.Straight.Surround
