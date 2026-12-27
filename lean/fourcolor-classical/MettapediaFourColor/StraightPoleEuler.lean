import MettapediaFourColor.StraightPoleShare

/-!
# Curvature forces a fork or a seven-petal repair
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

open Port.Height.Flood

variable [Fintype W] (geo : WheelGeometricDomain.Data R) (cov : Covered G)
  (pairs : PairedOnly G) (sparse : Sparse G)
include geo cov pairs sparse

theorem seven_supplied (euler :
    (Fives G).card + 6 * (LargeFaces G).card = (Directions G).card + 12) :
    ∃ v, Seven G v := by
  by_contra fail
  have b := Finset.sum_le_sum (s := LargeFaces G) fun v a =>
    rim_total geo cov pairs sparse (v := v) (Finset.mem_filter.mp a).2 (fun t => fail ⟨v,t⟩)
  have places : (Directions G).card = ∑ p ∈ LargeFaces G, G.degree p := by
    rw [Directions,Finset.card_sigma]
    exact Finset.sum_congr rfl fun p _ => card_neighborFinset_eq_degree G p
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,← Finset.mul_sum,← places] at b
  have good := pentagon_total geo cov pairs
  omega

end
end FourColor.Augment.Local.Straight.Surround
