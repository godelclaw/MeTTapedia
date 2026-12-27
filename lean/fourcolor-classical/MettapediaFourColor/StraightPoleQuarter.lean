import MettapediaFourColor.StraightPoleSolo

/-!
# Forty-eight quarters in any remaining obstruction with no close triangle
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

include geo in
theorem forty_eight [Fintype W]
    (euler : (Fives G).card + 6 * (LargeFaces G).card = (Directions G).card + 12)
    (cov : Covered G) (free : NoTriangle G) (bad : ∀ x, ¬FitsRim R x) :
    48 ≤ quarters G := by
  have a := bare_budget geo cov free
  have b := Finset.sum_le_sum (s := LargeFaces G) fun v _ => quarter_charge bad v
  have r := rim_or_hole (G := G)
  have places : (Directions G).card = ∑ p ∈ LargeFaces G, G.degree p := by
    rw [Directions,Finset.card_sigma]
    exact Finset.sum_congr rfl fun p _ => card_neighborFinset_eq_degree G p
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,
    smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← places] at b
  unfold quarters
  omega

/-- All large vertices are sevens and no two of them are adjacent. -/
def LowSeven (G : SimpleGraph W) [G.LocallyFinite] :=
  ∀ v, 7 ≤ G.degree v → G.degree v = 7 ∧ ¬Touch G v

theorem LowSeven.zero [Fintype W] (small : LowSeven G) : quarters G = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro v m
  simp [quarterAt,small v (Finset.mem_filter.mp m).2]

end
end FourColor.Augment.Local.Straight.Surround
