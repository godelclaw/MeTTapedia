import MettapediaFourColor.StraightPoleBareEdge
import MettapediaFourColor.StraightPoleCornerFive
import MettapediaFourColor.StraightPoleMiddleGap

/-!
# Supply from two paths with common outer edges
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
    (openR : OpenRims G)
include geo openR cov

theorem overpaid (euler : (Fives G).card + 6 * (LargeFaces G).card =
    (Directions G).card + 12) : ∃ v, 7 ≤ G.degree v ∧
      G.degree v < (rim_fives G v).card + 6 := by
  classical
  by_contra! h
  have sub : Fives G ⊆ (LargeFaces G).biUnion (rim_fives G) := by
    intro x m
    have d : G.degree x = 5 := (Finset.mem_filter.mp m).2
    obtain ⟨v,e,a⟩ := marked_five geo openR cov d
    exact Finset.mem_biUnion.mpr ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩,
      Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr e.symm,d⟩⟩
  have a := (Finset.card_le_card sub).trans Finset.card_biUnion_le
  have b := Finset.sum_le_sum (s := LargeFaces G) fun v m =>
    h v (Finset.mem_filter.mp m).2
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul] at b
  have places : (Directions G).card = ∑ p ∈ LargeFaces G, G.degree p := by
    rw [Directions,Finset.card_sigma]
    exact Finset.sum_congr rfl fun p _ => card_neighborFinset_eq_degree G p
  omega

theorem middle_supply (sparse : Sparse G) (euler : (Fives G).card + 6 * (LargeFaces G).card =
    (Directions G).card + 12) : ∃ v, Seven G v ∨ HotRim R v := by
  obtain ⟨v,high,h⟩ := overpaid geo cov openR euler
  refine ⟨v,or_iff_not_imp_left.mpr fun bad => ?_⟩
  obtain ⟨p,m⟩ := Finset.card_pos.mp (show 0 < (rim_fives G v).card by omega)
  obtain ⟨e,dp⟩ := Finset.mem_filter.mp m
  have low {x} (vx : G.Adj v x) : G.degree x ≤ 6 :=
    le_of_not_gt fun t => corner_clear geo cov openR high vx t
      ((G.mem_neighborFinset _ _).mp e) dp
  have no := apart_no_fan geo cov sparse high (openR v high).1
  exact (low_profile geo low (middle_gap geo cov openR high) no high bad).2 h

end
end FourColor.Augment.Local.Straight.Surround
