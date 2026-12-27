import MettapediaFourColor.StraightPoleThirds
import MettapediaFourColor.LocalPortFloodDirectionBalance

/-!
# Count the places available on the large rims
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Finite W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

def PairedOnly (G : SimpleGraph W) [G.LocallyFinite] :=
  ∀ v, 7 ≤ G.degree v → ¬Fork G v

variable (cov : Covered G) (sparse : Sparse G) (pairs : PairedOnly G)
include geo cov pairs

theorem all_touch (five : G.degree p = 5) : Touch G p := by
  by_contra no
  obtain ⟨v,t,f⟩ := bare_fork geo cov five no
  exact pairs v t.1 f

omit [Finite W] in
theorem rim_count [Fintype W] :
    (Fives G).card ≤ ∑ v ∈ LargeFaces G, (rim_fives G v).card := by
  classical
  have sub : Fives G ⊆ (LargeFaces G).biUnion (rim_fives G) := by
    intro x h
    have d : G.degree x = 5 := (Finset.mem_filter.mp h).2
    obtain ⟨v,e,a⟩ := all_touch geo cov pairs d
    exact Finset.mem_biUnion.mpr ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩,
      Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr e.symm,d⟩⟩
  exact (Finset.card_le_card sub).trans Finset.card_biUnion_le

include sparse

theorem rim_price (high : 7 ≤ G.degree v) :
    (rim_fives G v).card + (G.degree v + 2) / 3 ≤ G.degree v := by
  have h := third_bound geo high fun fan => pairs v high (fan_fork geo cov sparse high fan)
  omega

omit [Finite W] in
theorem price_count [Fintype W] :
    (Fives G).card + (∑ v ∈ LargeFaces G, (G.degree v + 2) / 3) ≤ (Directions G).card := by
  have h := Finset.sum_le_sum (s := LargeFaces G) fun v a =>
    rim_price geo cov sparse pairs (v := v) (Finset.mem_filter.mp a).2
  rw [Finset.sum_add_distrib] at h
  have places : (Directions G).card = ∑ p ∈ LargeFaces G, G.degree p := by
    rw [Directions,Finset.card_sigma]
    exact Finset.sum_congr rfl fun p _ => card_neighborFinset_eq_degree G p
  rw [places]
  exact (Nat.add_le_add_right (rim_count geo cov pairs) _).trans h

end
end FourColor.Augment.Local.Straight.Surround
