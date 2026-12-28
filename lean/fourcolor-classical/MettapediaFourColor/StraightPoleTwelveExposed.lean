import MettapediaFourColor.StraightPoleHalfVia

/-!
# Euler requires twelve pentagons touching active large vertices
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable [Fintype W]

include geo in
theorem spaced_budget (cov : Covered G) (alone : ApartBare G) (shut : NoStair R) :
    3 * (holes G).card ≤ ∑ v ∈ LargeFaces G, G.degree v / 2 := by
  have a := Finset.sum_le_sum (s := holes G) fun p m =>
    lower_three geo cov (mem_holes.mp m)
  have b : (∑ v ∈ LargeFaces G, ((holes G).filter (fun p => Via G p v)).card) ≤
      ∑ v ∈ LargeFaces G, G.degree v / 2 := by
    apply Finset.sum_le_sum
    intro v m
    exact upper_half geo alone shut (Finset.mem_filter.mp m).2
  have count (s : Finset W) (f : W → Prop) [DecidablePred f] :
      (s.filter f).card = ∑ x ∈ s, if f x then 1 else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
  rw [Finset.sum_const,smul_eq_mul,Nat.mul_comm] at a
  refine a.trans (le_trans ?_ b)
  simp only [count]
  rw [Finset.sum_comm]

def stairTax (G : SimpleGraph W) [G.LocallyFinite] :=
  ∑ v ∈ LargeFaces G, (3 * (G.degree v - 6) - G.degree v / 2)

theorem stair_slots : stairTax G + (∑ v ∈ LargeFaces G, G.degree v / 2) +
    18 * (LargeFaces G).card = 3 * (Directions G).card := by
  have places : (Directions G).card = ∑ p ∈ LargeFaces G, G.degree p := by
    rw [Directions,Finset.card_sigma]
    exact Finset.sum_congr rfl fun p _ => card_neighborFinset_eq_degree G p
  have u := Finset.sum_congr (s₁ := LargeFaces G) (s₂ := LargeFaces G) rfl
    (fun p h => show 3 * (G.degree p - 6) - G.degree p / 2 + G.degree p / 2 + 18 =
        3 * G.degree p from by
      have m : 7 ≤ G.degree p := (Finset.mem_filter.mp h).2
      omega)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,
    Nat.mul_comm _ 18,← Finset.mul_sum,← places] at u
  exact u

include geo in
theorem twelve_exposed (cov : Covered G) (alone : ApartBare G) (shut : NoStair R)
    (euler : (Fives G).card + 6 * (LargeFaces G).card = (Directions G).card + 12)
    (avoid : ∀ a, G.degree a = 7 → ¬Touch G a →
      ∀ p, G.Adj a p → G.degree p ≠ 5) :
    36 + stairTax G ≤ 3 * (exposedFives G).card := by
  have part : (holes G).card + highFives G = (Fives G).card := by
    rw [Nat.add_comm]
    exact Finset.card_filter_add_card_filter_not (s := Fives G) (p := Touch G)
  have := spaced_budget geo cov alone shut
  have := discounted avoid
  have := stair_slots (G := G)
  omega

end
end FourColor.Augment.Local.Straight.Surround
