import MettapediaFourColor.TriangularFlipSeparation

/-!
# An ear flip removes exactly one adjacency at a simple hub

The old hub keeps every neighbour except the target of the flipped spoke.
The statement concerns actual dart endpoints and remains valid when other
vertices have parallel edges.
-/
namespace FourColor.TriangularFlipHubAdjacency

open Equiv Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere TriangularFlip

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (d : R.D) (geometry : Geometry R)
  (distinct : Function.Injective (corner R d)) (simple : SimpleAt R (R.vertOf d))

include geometry distinct simple in
theorem adjacent_iff (v : V) :
    (rotationPrimalGraph (flipped R d geometry distinct)).Adj (R.vertOf d) v ↔
      (rotationPrimalGraph R).Adj (R.vertOf d) v ∧ v ≠ corner R d 1 := by
  constructor
  · rintro ⟨x,source,target⟩
    change R.D at x
    obtain ⟨old,away⟩ := (flipped_hub_fibre R d geometry distinct x).mp source
    have reverseForward : R.alpha x ≠ d := by
      intro same
      have reversed : x = R.alpha d :=
        (R.alpha_involutive x).symm.trans (congrArg R.alpha same)
      exact R.no_self_loops d (old.symm.trans (congrArg R.vertOf reversed))
    have reverseBackward : R.alpha x ≠ R.alpha d := fun same => away (R.alpha.injective same)
    change flipLabel R d (R.alpha x) = v at target
    rw [flip_label_away R d geometry distinct _ reverseForward reverseBackward] at target
    refine ⟨⟨x,old,target⟩,?_⟩
    intro lost
    have same := simple x d old rfl (target.trans lost)
    exact away same
  · rintro ⟨⟨x,source,target⟩,notLost⟩
    have forward : x ≠ d := by
      intro same
      exact notLost (target.symm.trans (congrArg (fun y => R.vertOf (R.alpha y)) same))
    have backward : x ≠ R.alpha d := by
      intro same
      exact R.no_self_loops d (source.symm.trans (congrArg R.vertOf same))
    have kept := retained_edge R d geometry distinct x forward backward
    rwa [source,target] at kept

end
end FourColor.TriangularFlipHubAdjacency
