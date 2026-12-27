import MettapediaFourColor.LocalPortFloodCut

/-!
# One face lies entirely on the small shore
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
  (C : cycleGraph 5 ↪g dual D sph)
  (six : CubicDualInternallySixConnected G)

open GoertzelV24CubicSmallBoundaryCycle GoertzelV24RotationVertexCutProfile
open GoertzelV24DualPathTransversal GoertzelV24PlanarBondBoundaryOrder
open GoertzelV24DeletedRegionRotationSplice GoertzelV24MinimalFaceSize
open GoertzelV24CubicFourEdgeConnectedSides
attribute [local instance] edgeDec

include sph in
theorem pure_face_count (cut : ExactSizedCyclicEdgeCut G 5)
    (inside : (G.induce {v | cut.side v}).Connected)
    (outside : (G.induce {v | ¬ cut.side v}).Connected)
    (small : Nat.card {v // cut.side v} = 5) :
    (orbitFacesAllOnSide D.toRotationSystem cut.side).card = 1 := by
  classical
  have regular : G.IsRegularOfDegree 3 :=
    fun v => (degree_instance_independent v _ _).trans
      ((D.toRotationSystem_isCubic_iff.mp sph.spherical.cubic) v)
  have connected : G.Connected := by
    simpa only [GoertzelV24SimpleGraphFaceDualConnectedness.rotationPrimalGraph_toRotationSystem_eq]
      using sph.primalConnected
  have boundary : crossingEdgeFinset G cut.side = cut.edgeCut := by
    ext e
    exact (mem_crossingEdgeFinset_iff cut.side e).trans (cut.hcut_eq e).symm
  have balance := card_crossing_add_twice_internal_eq_three_mul
    (fun v => (degree_instance_independent v _ _).trans (regular v)) cut.side
  rw [boundary, cut.hcard_eq, small] at balance
  have edges : Nat.card (G.induce {v | cut.side v}).edgeSet = 5 := by omega
  have edges' : (graphEdgesAllOnSide G cut.side).card = 5 := by
    rw [card_graphEdgesAllOnSide_eq_card_inducedEdgeSet]
    simpa only [Nat.card_eq_fintype_card] using edges
  let deleted := Finset.univ.filter (fun v => ¬ cut.side v)
  have keep_eq : deletedRegionKeep deleted = cut.side := by
    funext v
    apply propext
    simp [deletedRegionKeep, deleted]
  have ranks := GoertzelV24PlanarBondSpliceEuler.planarBond_exact_sideRanks_and_transitionCount
    D deleted sph.spherical
    (BridgelessSphericalCubicMapData.orbitFacesTwoSided _ sph) connected
    sph.vertexRotationCyclic (keep_eq ▸ inside) (keep_eq ▸ outside)
  have rank := ranks.1
  have vertices : sideVertexCount cut.side = 5 := by
    rw [sideVertexCount_eq_card_sideVertex, ← Nat.card_eq_fintype_card]
    exact small
  rw [keep_eq, vertices, edges'] at rank
  omega

end Flood

end
end FourColor.Augment.Local.Port.Height
