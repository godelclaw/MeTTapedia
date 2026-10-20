import MettapediaFourColor.SeparatedStarPacking
import MettapediaFourColor.JointWheelExterior

/-!
# Actual wheel supports inherit the supplied centre separation

Every hub, petal, hat and free attachment lies within two actual graph
steps of its hub. Centre separation by at least six therefore supplies
both disjoint supports and nonadjacent contracted clusters. No additional
separation factor is hidden in the quantitative packing estimate.
-/

namespace FourColor.JointWheelPacking

open SimpleGraph MatchedWheelOccurrence

noncomputable section

variable {V I : Type*} [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]

theorem support_within (P : MatchedWheelOccurrence.Data G) :
    P.support ⊆ (SeparatedStarPacking.ball G P.hub 2 : Set V) := by
  rintro x (((rfl | ⟨i, rfl⟩) | hat) | ⟨i, rfl⟩)
  · exact SeparatedStarPacking.self_mem_ball G P.hub 2
  · exact (SeparatedStarPacking.mem_ball_iff G P.hub (P.petal i) 2).mpr
      ⟨.cons ((P.hub_adj _).mpr ⟨i, rfl⟩) .nil, by simp⟩
  · obtain ⟨i, edge⟩ := P.incident x hat
    exact (SeparatedStarPacking.mem_ball_iff G P.hub x 2).mpr
      ⟨.cons ((P.hub_adj _).mpr ⟨i, rfl⟩) (.cons edge .nil), by simp⟩
  · exact (SeparatedStarPacking.mem_ball_iff G P.hub (P.free i) 2).mpr
      ⟨.cons ((P.hub_adj _).mpr ⟨i, rfl⟩) (.cons (P.free_adj i) .nil), by simp⟩

/-- Pure geometric separation supplies the exact guards used by the
simultaneous graph and planar-carrier operations. -/
theorem separated_guards (P : I → MatchedWheelOccurrence.Data G)
    (apart : ∀ i j, i ≠ j → (P j).hub ∉ SeparatedStarPacking.ball G (P i).hub 5) :
    JointWheelQuotient.Separated P ∧ JointWheelExterior.NoCross P := by
  constructor
  · intro i j different
    apply Set.disjoint_left.mpr
    intro x first second
    exact Finset.disjoint_left.mp
      (SeparatedStarPacking.two_balls_disjoint G (apart i j different))
      (support_within (P i) first) (support_within (P j) second)
  · intro i j different x first y second
    exact SeparatedStarPacking.two_balls_no_edge G (apart i j different)
      (support_within (P i) ((P i).cluster_subset_support first))
      (support_within (P j) ((P j).cluster_subset_support second))

end
end FourColor.JointWheelPacking
