import Mettapedia.GraphTheory.FourColor.OpenTanglePortReplacement
import Mettapedia.GraphTheory.FourColor.BoundaryAlternatingCycles

/-! # The boundary-cycle Euler formula for actual sewing

The exterior need not be connected. Ordered first returns on both
pieces determine the correction to the closed face count. The formula
keeps hidden faces and actual vertex and edge counts.
-/

namespace Mettapedia.GraphTheory.FourColor.OpenTangleBoundaryCycles

open Equiv Equiv.Perm
open GoertzelV24OpenTangleComposition GoertzelV24CompositeSeamMultigraph
open GoertzelV24CompositeSphericity GoertzelV24OrderedCutFaceReturnProfile
open GoertzelV24PermutationOrbitSurgery GoertzelV24OrbitCountCongr
open GoertzelV24FaceOrbitPartitionBridge OpenTangleMarkedFace
open GoertzelV24RetainedSpliceFaceCount
open OpenTanglePortReplacement OpenTangleReplacementEuler OpenTangleRewireFaces
open SerialTangleFaceTransfer SerialTangleFaceCode FaceReturnSum
open BoundaryAlternatingCycles

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V W I J L R : Type*}

def BoundaryHit : Carrier I J L R → Prop := Sum.elim Boundary Boundary

theorem seam_hit (d : Carrier I J L R) (h : IsSeam d) : BoundaryHit d := by
  rcases d with (i | l) | (j | r) <;> exact h

def coordinate (m : L ≃ R) : {d : Carrier I J L R // BoundaryHit d} ≃ R ⊕ R :=
  Equiv.subtypeSum.trans
    (Equiv.sumCongr ((boundaryCoordinate I L).trans m) (boundaryCoordinate J R))

variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]

theorem coordinate_return (left : OpenTangleData V I L)
    (right : OpenTangleData W J R) (m : L ≃ R) :
    (coordinate (I := I) (J := J) m).permCongr
        (nextHitPerm (Equiv.sumCongr (openPhi left) (openPhi right)) BoundaryHit) =
      Equiv.sumCongr (m.permCongr (returnCode left)) (returnCode right) := by
  unfold BoundaryHit
  rw [nextHitPerm_sum]
  ext x
  rcases x with x | x <;> rfl

theorem coordinate_swap (m : L ≃ R) :
    (coordinate (I := I) (J := J) m).permCongr
        (observedSwap m BoundaryHit seam_hit) = Equiv.sumComm R R := by
  ext x
  rcases x with x | x
  · change Sum.inr (m (m.symm x)) = Sum.inr x
    rw [m.apply_symm_apply]
  · change Sum.inl (m (m.symm x)) = Sum.inl x
    rw [m.apply_symm_apply]

/-- Sewing correction in the actual port names. The product acts in
Lean's order: exterior return first, then interior return. -/
theorem face_count (left : OpenTangleData V I L)
    (right : OpenTangleData W J R) (m : L ≃ R) :
    Fintype.card (GoertzelV24FaceOrbitIncidence.OrbitFace
        (left.composeRotationSystem right m)) +
        orbitCount (returnCode left) + orbitCount (returnCode right) =
      (openPhi left).partition.parts.card + (openPhi right).partition.parts.card +
        orbitCount (returnCode right * m.permCongr (returnCode left)) := by
  have hf := observed_face_count left right m BoundaryHit seam_hit
  have before := card_permCongr_partition_parts (coordinate (I := I) (J := J) m)
    (nextHitPerm (Equiv.sumCongr (openPhi left) (openPhi right)) BoundaryHit)
  rw [coordinate_return, cycle_count_sum] at before
  have leftCount := card_permCongr_partition_parts m (returnCode left)
  have after := card_permCongr_partition_parts (coordinate (I := I) (J := J) m)
    (nextHitPerm (Equiv.sumCongr (openPhi left) (openPhi right)) BoundaryHit *
      observedSwap m BoundaryHit seam_hit)
  rw [Equiv.permCongr_mul, coordinate_return, coordinate_swap] at after
  have ha := orbit_count (m.permCongr (returnCode left)) (returnCode right)
  simp only [orbitCount, card_permOrbit_eq_card_partition_parts] at ha
  rw [show orbitCount (returnCode left) = (returnCode left).partition.parts.card from
      card_permOrbit_eq_card_partition_parts _,
    show orbitCount (returnCode right) = (returnCode right).partition.parts.card from
      card_permOrbit_eq_card_partition_parts _,
    show orbitCount (returnCode right * m.permCongr (returnCode left)) =
      (returnCode right * m.permCongr (returnCode left)).partition.parts.card from
      card_permOrbit_eq_card_partition_parts _]
  change Fintype.card (GoertzelV24FaceOrbitIncidence.OrbitFace
    (left.composeRotationSystem right m)) + _ = _ at hf
  change (Equiv.Perm.partition (Equiv.sumCongr (m.permCongr (returnCode left))
    (returnCode right) * Equiv.sumComm R R)).parts.card = _ at ha
  omega

end
end Mettapedia.GraphTheory.FourColor.OpenTangleBoundaryCycles
