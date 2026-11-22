import MettapediaFourColor.EulerianFourStarReconstruction

/-!
# Nonadjacent neighbours of a four-star are opposite

This reads the actual spherical rotation. Consecutive neighbours are
joined by the intervening triangular face, so a distinct nonadjacent
neighbour must occupy position two.
-/
namespace FourColor.FourStarOppositeNonedge

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere EulerianFourStar

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (d : R.D) (geometry : Geometry R)
  (four : degree R (R.vertOf d) = 4)

include geometry four in
theorem opposite (v : V) (edge : (rotationPrimalGraph R).Adj (R.vertOf d) v)
    (different : neighbour R d 0 ≠ v)
    (nonadjacent : ¬ (rotationPrimalGraph R).Adj (neighbour R d 0) v) :
    neighbour R d 2 = v := by
  obtain ⟨x,source,target⟩ := edge
  obtain ⟨i,same⟩ := hub_dart R d geometry four x source
  have reading : neighbour R d i = v :=
    (congrArg (fun x => R.vertOf (R.alpha x)) same).trans target
  fin_cases i
  · exact (different reading).elim
  · apply False.elim
    apply nonadjacent
    rw [← reading]
    exact (show (rotationPrimalGraph R).Adj (neighbour R d 1) (neighbour R d 0) from
      ⟨rim R d 1,R.vert_rho _,back_source R d geometry four 1⟩).symm
  · exact reading
  · apply False.elim
    apply nonadjacent
    rw [← reading]
    exact ⟨rim R d 0,R.vert_rho _,back_source R d geometry four 0⟩

end
end FourColor.FourStarOppositeNonedge
