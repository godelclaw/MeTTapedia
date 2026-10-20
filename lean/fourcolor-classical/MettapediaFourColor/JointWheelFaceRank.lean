import MettapediaFourColor.JointWheelRegionCounts
import MettapediaFourColor.EvenWheelFaceRank

/-!
# Facial rank bounds add across separated contracted wheels

Every completely removed triangular face lies inside one actual connected
cluster. The existing connected-side cycle-space bound applies to each
cluster and adds over the finite family. Neither an enumeration of faces
nor a noncolourability hypothesis is part of the argument.
-/

namespace FourColor.JointWheelFaceRank

open SimpleGraph MatchedWheelOccurrence JointWheelQuotient
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24PlanarBondBoundaryOrder
open GoertzelV24FaceDualConnectedness
open GoertzelV24RetainedSpliceFaceCount
open ExceptionalOverlap

noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] (P : I → MatchedWheelOccurrence.Data G) (separated : Separated P)
  (rotation : SimpleGraphDartRotation.Data G) (tri : Triangular rotation)

abbrev Removed := NonHitOrbit (QuotientDartGeometry.original rotation).face
  (QuotientDartGeometry.keep (quotient P separated))

abbrev Pure (i : I) := {f : OrbitFace rotation.toRotationSystem //
  f ∈ orbitFacesAllOnSide rotation.toRotationSystem (fun x => x ∈ (P i).cluster)}

theorem removed_lies_in_cluster (face : Removed P separated rotation) :
    ∃ i, face.val ∈ orbitFacesAllOnSide rotation.toRotationSystem
      (fun x => x ∈ (P i).cluster) := by
  classical
  let root := face.val.out
  have rootFace : dartOrbitFace rotation.toRotationSystem root = face.val :=
    Quotient.out_eq _
  have dead (d : G.Dart) (on_face : dartOrbitFace rotation.toRotationSystem d = face.val) :
      ¬ QuotientDartGeometry.keep (quotient P separated) d := by
    intro kept
    exact face.property ⟨d, kept, on_face⟩
  obtain ⟨i, hi, _⟩ := (JointWheelRegionCounts.not_kept_iff P separated root).mp
    (dead root rootFace)
  refine ⟨i, (mem_orbitFacesAllOnSide_iff _ _ _).mpr ?_⟩
  intro d on_face
  have same : rotation.toRotationSystem.phi.SameCycle root d :=
    Quotient.exact (rootFace.trans ((mem_orbitFaceDarts_iff _ _ _).mp on_face).symm)
  have step (e : G.Dart) (on_cycle : rotation.toRotationSystem.phi.SameCycle root e) :
      (e.fst ∈ (P i).cluster) =
        ((rotation.toRotationSystem.phi e).fst ∈ (P i).cluster) := by
    have sameFace : dartOrbitFace rotation.toRotationSystem e = face.val :=
      (Quotient.sound on_cycle).symm.trans rootFace
    have labels : quotient P separated e.fst =
        quotient P separated (rotation.toRotationSystem.phi e).fst := by
      change quotient P separated e.fst =
        quotient P separated (rotation.vertexRotation e.symm).fst
      rw [rotation.vertexRotation_fst]
      exact not_ne_iff.mp (dead e sameFace)
    apply propext
    rw [← quotient_eq_hub_iff P separated i e.fst,
      ← quotient_eq_hub_iff P separated i (rotation.toRotationSystem.phi e).fst, labels]
  exact (predicate_eq_of_sameCycle_of_step_eq rotation.toRotationSystem.phi
    (fun e : G.Dart => e.fst ∈ (P i).cluster) root step same).mp hi

def removedFaceEmbedding : Removed P separated rotation ↪ Σ i, Pure P rotation i where
  toFun f := ⟨(removed_lies_in_cluster P separated rotation f).choose,
    ⟨f.val, (removed_lies_in_cluster P separated rotation f).choose_spec⟩⟩
  inj' _ _ same := Subtype.ext (congrArg (fun x => x.2.val) same)

theorem removed_count_le [Fintype I] :
    Nat.card (Removed P separated rotation) ≤ ∑ i, Nat.card (Pure P rotation i) := by
  rw [← Nat.card_sigma]
  exact Nat.card_le_card_of_injective _ (removedFaceEmbedding P separated rotation).injective

include tri in
/-- An actual petal/free edge supplies a face which is not wholly inside
the selected cluster. This is geometric, independent of all colourings. -/
theorem cluster_rank
    (dual_connected : (interiorDualGraph
      (orbitFaceBoundary rotation.toRotationSystem)
      (Finset.univ : Finset (OrbitFace rotation.toRotationSystem))).Connected)
    (i : I) :
    Nat.card (Pure P rotation i) + Nat.card (P i).cluster ≤
      Nat.card (G.induce (P i).cluster).edgeSet + 1 := by
  classical
  have bound := pureSideFace_cycleRankBound_of_connected rotation
    (TriangularRotationFaces.two_sided rotation tri) dual_connected
    (fun x => x ∈ (P i).cluster) (P i).cluster_connected (by
      let d : G.Dart := ⟨((P i).free 0, (P i).petal 0), ((P i).free_adj 0).symm⟩
      refine ⟨dartOrbitFace rotation.toRotationSystem d, ?_⟩
      intro pure
      have all := (mem_orbitFacesAllOnSide_iff _ _ _).mp pure
      exact (P i).free_not_cluster 0 (all d ((mem_orbitFaceDarts_iff _ _ _).mpr rfl)))
  rw [sideVertexCount_eq_card_sideVertex,
    card_graphEdgesAllOnSide_eq_card_inducedEdgeSet] at bound
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at bound
  have faces : Nat.card (Pure P rotation i) =
      (orbitFacesAllOnSide rotation.toRotationSystem (fun x => x ∈ (P i).cluster)).card := by
    simp only [Pure, Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [faces]
  exact bound

include tri in
theorem summed_rank [Fintype I]
    (dual_connected : (interiorDualGraph
      (orbitFaceBoundary rotation.toRotationSystem)
      (Finset.univ : Finset (OrbitFace rotation.toRotationSystem))).Connected) :
    Nat.card (Removed P separated rotation) + ∑ i, Nat.card (P i).cluster ≤
      (∑ i, Nat.card (G.induce (P i).cluster).edgeSet) + Fintype.card I := by
  have summed := Finset.sum_le_sum
    (s := (Finset.univ : Finset I)) (fun i _ => cluster_rank P rotation tri dual_connected i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_one] at summed
  have removed := removed_count_le P separated rotation
  omega

end
end FourColor.JointWheelFaceRank
