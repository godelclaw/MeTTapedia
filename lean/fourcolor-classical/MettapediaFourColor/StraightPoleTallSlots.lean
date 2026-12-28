import MettapediaFourColor.StraightPoleFourDemand

/-!
# Counting the large vertices and angular excess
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


def tallExtras (G : SimpleGraph W) [G.LocallyFinite] :=
  ∑ v ∈ LargeFaces G, (G.degree v - 7)

def sevenCount (G : SimpleGraph W) [G.LocallyFinite] :=
  ((LargeFaces G).filter (fun v => G.degree v = 7)).card

def highFives (G : SimpleGraph W) [G.LocallyFinite] :=
  ((Fives G).filter (Touch G)).card

theorem tall_slots (G : SimpleGraph W) [G.LocallyFinite] :
    (Directions G).card = 7 * (LargeFaces G).card + tallExtras G := by
  have places : (Directions G).card = ∑ p ∈ LargeFaces G, G.degree p := by
    rw [Directions,Finset.card_sigma]
    exact Finset.sum_congr rfl fun p _ => card_neighborFinset_eq_degree G p
  have h := Finset.sum_congr (s₁ := LargeFaces G) rfl fun v hv =>
    Nat.add_sub_of_le (show 7 ≤ G.degree v from (Finset.mem_filter.mp hv).2)
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul] at h
  unfold tallExtras
  omega

theorem tall_sevens (G : SimpleGraph W) [G.LocallyFinite] :
    (LargeFaces G).card ≤ sevenCount G + tallExtras G := by
  have h := Finset.sum_le_sum (s := LargeFaces G)
    (f := fun _ => 1) (g := fun v => (if G.degree v = 7 then 1 else 0) + (G.degree v - 7))
    (fun v hv => by have : 7 ≤ G.degree v := (Finset.mem_filter.mp hv).2; split <;> omega)
  rw [Finset.sum_const,smul_eq_mul,mul_one,Finset.sum_add_distrib,← Finset.sum_filter,
    Finset.sum_const,smul_eq_mul,mul_one] at h
  exact h

theorem hex_high_disjoint (G : SimpleGraph W) [G.LocallyFinite] :
    hexEdges G + highFives G ≤ (Directions G).card := by
  have lower := rim_or_hole (G := G)
  have part := Finset.card_filter_add_card_filter_not (s := Fives G) (p := Touch G)
  unfold holes at lower
  have upper : (∑ a ∈ LargeFaces G, ((hexRim G a).card + (rim_fives G a).card)) ≤
      ∑ a ∈ LargeFaces G, G.degree a := by
    apply Finset.sum_le_sum
    intro a _
    have sep : Disjoint (hexRim G a) (rim_fives G a) := by
      refine Finset.disjoint_left.mpr fun z u v => ?_
      have := (Finset.mem_filter.mp u).2
      have := (Finset.mem_filter.mp v).2
      omega
    rw [← Finset.card_union_of_disjoint sep,← card_neighborFinset_eq_degree]
    exact Finset.card_le_card (Finset.union_subset
      (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have places : (Directions G).card = ∑ p ∈ LargeFaces G, G.degree p := by
    rw [Directions,Finset.card_sigma]
    exact Finset.sum_congr rfl fun p _ => card_neighborFinset_eq_degree G p
  rw [Finset.sum_add_distrib,← places] at upper
  unfold hexEdges highFives
  omega

end
end FourColor.Augment.Local.Straight.Surround
