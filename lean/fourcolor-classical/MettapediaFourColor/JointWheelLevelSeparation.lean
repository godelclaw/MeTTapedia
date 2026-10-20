import MettapediaFourColor.FiniteStarRotation
import MettapediaFourColor.JointWheelPacking

/-!
# Separation certified by actual graph levels

A level changes by at most one across an edge. A level gap of at least
six therefore separates two wheel supports. This proves the geometric
guards without evaluating concrete recursive graph balls.
-/

namespace FourColor.JointWheelLevelSeparation

open SimpleGraph

variable {V I : Type*} [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]

omit [DecidableEq V] in
theorem separated_guards (P : I → MatchedWheelOccurrence.Data G) (level : V → ℕ)
    (step : ∀ u v, G.Adj u v → level v ≤ level u + 1)
    (gap : ∀ i j, i ≠ j →
      level (P i).hub + 5 < level (P j).hub ∨
        level (P j).hub + 5 < level (P i).hub) :
    JointWheelQuotient.Separated P ∧ JointWheelExterior.NoCross P := by
  classical
  apply JointWheelPacking.separated_guards
  intro i j different
  rcases gap i j different with forward | backward
  · exact FiniteStarRotation.not_mem_ball_of_level G level step (P i).hub (P j).hub 5 forward
  · intro near
    exact FiniteStarRotation.not_mem_ball_of_level G level step (P j).hub (P i).hub 5 backward
      ((SeparatedStarPacking.mem_ball_symm G (P i).hub (P j).hub 5).mp near)

end FourColor.JointWheelLevelSeparation
