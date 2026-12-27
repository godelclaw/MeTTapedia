import MettapediaFourColor.LocalPortFloodDegree

/-!
# An induced pentagon surrounds an actual degree-five face
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24FaceDualConnectedness GoertzelV24BridgelessFaceTwoSided
open EvenWheelBoundaryReading
open Fin.NatCast
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

attribute [local instance] perimeterNeighbours
open FourColor.Augment.Local.Port.Wheel

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
  (uniq : PairwiseUniqueSharedInteriorEdges (orbitFaceBoundary D.toRotationSystem) Finset.univ)
  (g : Geometry G)
  (five : CyclicallyFiveEdgeConnected G)
  (six : CubicDualInternallySixConnected G)
open GoertzelV24CubicSmallBoundaryCycle GoertzelV24RotationVertexCutProfile
open GoertzelV24PlanarBondBoundaryOrder GoertzelV24MinimalFaceSize
open GoertzelV24OrbitFaceWalk GoertzelV24OrbitFaceTwoSided
attribute [local instance] edgeDec

include g six uniq in
theorem common_neighbor (C : cycleGraph 5 ↪g dual D sph) :
    ∃ f : OrbitFace D.toRotationSystem,
      (dual D sph).degree f = 5 ∧ ∀ i, (dual D sph).Adj f (C i) := by
  classical
  obtain ⟨cut, boundary, inside, outside, small⟩ :=
    exists_small_shore D sph uniq C six
  have count := pure_face_count D sph cut inside outside small
  obtain ⟨f, member⟩ := Finset.card_pos.mp (show 0 <
    (orbitFacesAllOnSide D.toRotationSystem cut.side).card by omega)
  have pure := (mem_orbitFacesAllOnSide_iff _ _ _).mp member
  obtain ⟨length, covers⟩ := pure_face_geometry D sph g cut.side small f pure
  have crosses (i : Fin 5) : EdgeCrossesVertexSide G cut.side
      (crossing D sph uniq C i) := by
    apply (cut.hcut_eq _).mp
    rw [boundary]
    exact crossing_mem D sph uniq C i
  have different (i : Fin 5) : f ≠ C i := by
    intro eq
    have on_face := crossing_left D sph uniq C i
    rw [← eq] at on_face
    have all := InducedFiveCycleFilling.pure_edge_endpoints D cut.side f pure _ on_face
    obtain ⟨v, w, hv, hw, _, outside⟩ := crosses i
    exact outside (all w hw)
  refine ⟨f, (dual_degree D sph uniq f).trans length, fun i => ?_⟩
  let e := crossing D sph uniq C i
  obtain ⟨v, w, hv, _hw, chosen, _not_chosen⟩ := crosses i
  obtain ⟨d, based, on_face⟩ := covers v chosen
  have incident : D.toRotationSystem.vertOf d ∈ D.toRotationSystem.endpoints e := by
    change d.fst ∈ D.toRotationSystem.endpoints e
    rw [based]
    exact (mem_simpleGraphRotationSystem_endpoints_iff D e v).mpr hv
  let cubic := PhysicalForkCodeFaces.cubic3_of D.toRotationSystem
    sph.spherical.cubic sph.vertexRotationCyclic
  have left := ActualDualRotation.face_mem_vertex_triangle D.toRotationSystem
    cubic d incident
    (crossing_left D sph uniq C i)
  have right := ActualDualRotation.face_mem_vertex_triangle D.toRotationSystem
    cubic d incident
    (crossing_right D sph uniq C i)
  have corners := ActualDualRotation.corner_of_three_members (turn D sph uniq)
    (triangle_faces D sph uniq)
    (ActualDualRotation.corner_at_vertex D.toRotationSystem
      (BridgelessSphericalCubicMapData.orbitFacesTwoSided _ sph)
      uniq sph.spherical.cubic
      sph.vertexRotationCyclic d)
    (a := f) (b := C i) (c := C (i + 1))
    (by rw [← on_face]; simp)
    (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at left ⊢
      exact left.imp_right Or.symm)
    (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at right ⊢
      exact right.imp_right Or.symm)
    (different i) ((C.map_adj_iff.mpr (by
      have step : ∀ j : Fin 5, (cycleGraph 5).Adj j (j + 1) := by decide +kernel
      exact step i)).ne) (different (i + 1)).symm
  rcases corners with corner | corner
  · exact corner.1
  · exact corner.2.1

end Flood

end
end FourColor.Augment.Local.Port.Height
