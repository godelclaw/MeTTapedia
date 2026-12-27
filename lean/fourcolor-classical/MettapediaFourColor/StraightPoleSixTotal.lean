import MettapediaFourColor.StraightPoleSixBudget

/-!
# Only intermediate isolated degrees can contribute to the weighted deficit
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


def owingSix (G : SimpleGraph W) [G.LocallyFinite] (v : W) :=
  if 8 ≤ G.degree v ∧ ¬Touch G v then
    min (36 - G.degree v) (6 * (rim_fives G v).card + 2 * (G.degree v / 2) + 36 - 6 * G.degree v)
  else 0

def debtSix (G : SimpleGraph W) [G.LocallyFinite] :=
  ∑ v ∈ LargeFaces G, owingSix G v

include geo in
theorem six_at (cov : Covered G) (thin : Sparse G) (free : NoTriangle G)
    (high : 7 ≤ G.degree v)
    (lone : G.degree v < (rim_fives G v).card + 6 → ¬Touch G v)
    (bad : ∀ x, ¬FitsRim R x) :
    6 * (rim_fives G v).card + allowance G v + 36 ≤ 6 * G.degree v + owingSix G v := by
  by_cases touch : Touch G v
  · have h : (rim_fives G v).card + 6 ≤ G.degree v :=
      le_of_not_gt fun t => lone t touch
    simp only [allowance,touch,↓reduceIte]
    omega
  by_cases d : G.degree v = 7
  · rw [isolated_empty bad d touch,Finset.card_empty]
    simp [allowance,touch,d]
  have wide : 8 ≤ G.degree v := by omega
  have third := third_bound geo high (apart_no_fan geo cov thin high (free v high))
  simp only [allowance,owingSix,touch,wide,not_false_eq_true,and_self,↓reduceIte]
  omega

include geo in
theorem six_total (euler : (Fives G).card + 6 * (LargeFaces G).card = (Directions G).card + 12)
    (cov : Covered G) (thin : Sparse G) (free : NoTriangle G)
    (lone : ∀ v, 7 ≤ G.degree v → G.degree v < (rim_fives G v).card + 6 → ¬Touch G v)
    (bad : ∀ x, ¬FitsRim R x) : 72 ≤ debtSix G := by
  have a := six_budget geo cov free
  have b := Finset.sum_le_sum (s := LargeFaces G) fun v m =>
    six_at geo cov thin free (Finset.mem_filter.mp m).2
      (lone _ (Finset.mem_filter.mp m).2) bad
  have r := rim_or_hole (G := G)
  have places : (Directions G).card = ∑ p ∈ LargeFaces G, G.degree p := by
    rw [Directions,Finset.card_sigma]
    exact Finset.sum_congr rfl fun p _ => card_neighborFinset_eq_degree G p
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,
    smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← places] at b
  unfold debtSix
  omega

theorem debt_zero (avoid : ∀ x, G.degree x ≤ 7 ∨ 36 ≤ G.degree x) : debtSix G = 0 := by
  apply Finset.sum_eq_zero
  intro v m
  have := avoid v
  unfold owingSix
  split <;> omega

end
end FourColor.Augment.Local.Straight.Surround
