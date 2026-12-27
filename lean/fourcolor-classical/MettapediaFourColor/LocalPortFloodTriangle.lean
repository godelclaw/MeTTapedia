import MettapediaFourColor.LocalPortFloodGain
import Mettapedia.GraphTheory.FourColor.CyclicFiveDualTriangle

/-!
# Actual dual triangles from cyclic connectivity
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

open GoertzelV24CyclicFiveFaceIntersections

include sph g five in
theorem unique_edges :
    PairwiseUniqueSharedInteriorEdges (orbitFaceBoundary D.toRotationSystem) Finset.univ :=
  pairwiseUniqueSharedInteriorEdges_of_cyclicallyFiveEdgeConnected
    D (BridgelessSphericalCubicMapData.orbitFacesTwoSided _ sph) g.conn
    sph.spherical sph.vertexRotationCyclic five

theorem triangle_faces : Triangular (turn D sph uniq) :=
  ActualDualRotation.triangular _ _ _ sph.spherical.cubic sph.vertexRotationCyclic

include g five in
theorem triangle_facial {a b c : OrbitFace D.toRotationSystem}
    (ab : (dual D sph).Adj a b)
    (bc : (dual D sph).Adj b c)
    (ca : (dual D sph).Adj c a) :
    Corner (turn D sph uniq) a b c ∨
      Corner (turn D sph uniq) a c b := by
  let RS := D.toRotationSystem
  let unique := uniq
  have two := BridgelessSphericalCubicMapData.orbitFacesTwoSided _ sph
  have hab := (ActualDualRotation.dual_adj_iff RS two).mp ab
  have hbc := (ActualDualRotation.dual_adj_iff RS two).mp bc
  have hca := (ActualDualRotation.dual_adj_iff RS two).mp ca
  let e := sharedInteriorEdgeOfAdjOfPairwiseUnique (orbitFaceBoundary RS)
    Finset.univ unique hab
  let f := sharedInteriorEdgeOfAdjOfPairwiseUnique (orbitFaceBoundary RS)
    Finset.univ unique hbc
  obtain ⟨v, he, hf, _⟩ :=
    CyclicFiveDualTriangle.exists_vertex_mem_three_shared_edges_of_dual_triangle D
      (fun v => (SimpleGraph.degree_instance_independent v _ _).trans (g.cubic v))
      five sph.spherical two
      g.conn sph.vertexRotationCyclic hab hbc hca
  have ve : v ∈ RS.endpoints e :=
    (GoertzelV24RotationVertexCutProfile.mem_simpleGraphRotationSystem_endpoints_iff
      D e v).mpr he
  have vf : v ∈ RS.endpoints f :=
    (GoertzelV24RotationVertexCutProfile.mem_simpleGraphRotationSystem_endpoints_iff
      D f v).mpr hf
  obtain ⟨d, _, hd⟩ := RS.mem_endpoints_iff.mp ve
  have cubic := PhysicalForkCodeFaces.cubic3_of RS sph.spherical.cubic
    sph.vertexRotationCyclic
  have ha := ActualDualRotation.face_mem_vertex_triangle RS cubic d
    (hd.symm ▸ ve)
    (sharedInteriorEdgeOfAdjOfPairwiseUnique_mem_faceBoundary_left
      (orbitFaceBoundary RS) Finset.univ unique hab)
  have hb := ActualDualRotation.face_mem_vertex_triangle RS cubic d
    (hd.symm ▸ ve)
    (sharedInteriorEdgeOfAdjOfPairwiseUnique_mem_faceBoundary_right
      (orbitFaceBoundary RS) Finset.univ unique hab)
  have hc := ActualDualRotation.face_mem_vertex_triangle RS cubic d
    (hd.symm ▸ vf)
    (sharedInteriorEdgeOfAdjOfPairwiseUnique_mem_faceBoundary_right
      (orbitFaceBoundary RS) Finset.univ unique hbc)
  apply ActualDualRotation.corner_of_three_members (turn D sph uniq)
    (triangle_faces D sph uniq)
    (ActualDualRotation.corner_at_vertex RS two unique
      sph.spherical.cubic sph.vertexRotationCyclic d)
    (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
      exact ha.imp_right Or.symm)
    (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb ⊢
      exact hb.imp_right Or.symm)
    (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc ⊢
      exact hc.imp_right Or.symm)
    ab.ne bc.ne ca.ne

end Flood

end
end FourColor.Augment.Local.Port.Height
