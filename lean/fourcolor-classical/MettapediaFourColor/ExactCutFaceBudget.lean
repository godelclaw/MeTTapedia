import Mettapedia.GraphTheory.FourColor.ExactSizedCyclicEdgeCut
import Mettapedia.GraphTheory.FourColor.CyclicCutFaceBudget

/-!
# Actual facial budgets at arbitrary exact cut width

The connected spherical bond argument is independent of the old
size-at-most-four cut structure. This version keeps the exact width,
literal transition faces and their two crossing occurrences, including
width five. It does not assume simple shore boundaries or identify a
numerical budget with an inward peeled ring.
-/
namespace FourColor.ExactCutFaceBudget

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24TwoEdgeCutMinimality GoertzelV24OrbitFaceTwoSided
open GoertzelV24RotationVertexCutProfile GoertzelV24DeletedRegionRotationSplice
open GoertzelV24ComplementaryRegionBoundaryOrder GoertzelV24PlanarBondBoundaryOrder
open GoertzelV24CutTransitionFaceCount
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ}

def faces (data : Data G) (cut : ExactSizedCyclicEdgeCut G n) :
    Finset (OrbitFace data.toRotationSystem) :=
  cutSideTransitionFaces data.toRotationSystem (exactCutVertexSide cut)

theorem face_count (data : Data G)
    (sphere : BridgelessSphericalCubicMapData data.toRotationSystem)
    (two : OrbitFacesTwoSided data.toRotationSystem)
    (cut : ExactSizedCyclicEdgeCut G n)
    (inside : (G.induce {v | cut.side v}).Connected)
    (outside : (G.induce {v | ¬ cut.side v}).Connected) :
    (faces data cut).card = n := by
  have connected : G.Connected := by
    simpa only [GoertzelV24SimpleGraphFaceDualConnectedness.rotationPrimalGraph_toRotationSystem_eq]
      using sphere.primalConnected
  have dual := orbitFaceInteriorDual_connected data.toRotationSystem sphere.spherical.cubic
    sphere.primalConnected sphere.vertexRotationCyclic
  have retained : (G.induce {v | deletedRegionKeep (exactCutVertexSide cut) v}).Connected := by
    have same : {v : V | deletedRegionKeep (exactCutVertexSide cut) v} = {v | ¬ cut.side v} := by
      ext v
      simp [deletedRegionKeep]
    rw [same]
    exact outside
  have removed : (G.induce {v | ¬ deletedRegionKeep (exactCutVertexSide cut) v}).Connected := by
    have same : {v : V | ¬ deletedRegionKeep (exactCutVertexSide cut) v} = {v | cut.side v} := by
      ext v
      simp [deletedRegionKeep]
    rw [same]
    exact inside
  have unique := cutFacesHaveUniqueRetainedBoundaryDart_of_connected_sides data
    (exactCutVertexSide cut) sphere.spherical two dual connected retained removed
  have count := card_cutSideTransitionFaces_eq_crossingEdges_of_unique
    data.toRotationSystem (exactCutVertexSide cut) unique
  rw [vertexSetCrossingEdges_exactCutVertexSide,cut.hcard_eq] at count
  exact count

theorem face_crossings (data : Data G)
    (sphere : BridgelessSphericalCubicMapData data.toRotationSystem)
    (two : OrbitFacesTwoSided data.toRotationSystem)
    (cut : ExactSizedCyclicEdgeCut G n)
    (inside : (G.induce {v | cut.side v}).Connected)
    (outside : (G.induce {v | ¬ cut.side v}).Connected)
    (face : OrbitFace data.toRotationSystem) (touched : face ∈ faces data cut) :
    (orbitFaceSideTransitionDarts data.toRotationSystem
      (deletedRegionKeep (exactCutVertexSide cut)) face).card = 2 := by
  have count := face_count data sphere two cut inside outside
  have same : (vertexSetCrossingEdges data.toRotationSystem (exactCutVertexSide cut)).card ≤
      (cutSideTransitionFaces data.toRotationSystem (exactCutVertexSide cut)).card := by
    rw [vertexSetCrossingEdges_exactCutVertexSide,cut.hcard_eq]
    exact Nat.le_of_eq count.symm
  have atMost := cutFacesHaveAtMostTwoTransitions_of_crossingEdges_le_touchedFaces
    data.toRotationSystem (exactCutVertexSide cut) same
  have lower := two_le_card_orbitFaceSideTransitionDarts_of_mem
    data.toRotationSystem (exactCutVertexSide cut) face touched
  obtain ⟨d,rfl⟩ := exists_dartOrbitFace_eq data.toRotationSystem face
  have upper := atMost d
  rw [← orbitFaceSideTransitionDarts_dartOrbitFace] at upper
  omega

theorem perimeter_budget (data : Data G)
    (sphere : BridgelessSphericalCubicMapData data.toRotationSystem)
    (two : OrbitFacesTwoSided data.toRotationSystem)
    (lengths : ∀ d, (data.toRotationSystem.faceOrbit d).card ≤ 6)
    (cut : ExactSizedCyclicEdgeCut G n)
    (inside : (G.induce {v | cut.side v}).Connected)
    (outside : (G.induce {v | ¬ cut.side v}).Connected) :
    (faces data cut).card = n ∧
      (∑ face ∈ faces data cut, (orbitFaceDarts data.toRotationSystem face).card) ≤ 6*n ∧
      (∑ face ∈ faces data cut, ((orbitFaceDarts data.toRotationSystem face).card-2)) ≤ 4*n := by
  have count := face_count data sphere two cut inside outside
  have bound (face : OrbitFace data.toRotationSystem) :
      (orbitFaceDarts data.toRotationSystem face).card ≤ 6 := by
    obtain ⟨d,rfl⟩ := exists_dartOrbitFace_eq data.toRotationSystem face
    rw [orbitFaceDarts_dartOrbitFace_eq_faceOrbit]
    exact lengths d
  refine ⟨count,?_,?_⟩
  · calc
      _ ≤ ∑ _face ∈ faces data cut, 6 := Finset.sum_le_sum (fun face _ => bound face)
      _ = 6*n := by simp [count,Nat.mul_comm]
  · calc
      _ ≤ ∑ _face ∈ faces data cut, 4 := Finset.sum_le_sum (fun face _ => by
        have h := bound face
        omega)
      _ = 4*n := by simp [count,Nat.mul_comm]

end
end FourColor.ExactCutFaceBudget
