import MettapediaFourColor.LocalPortFloodTriangle

/-!
# A diagonal from a four-edge cut on the actual sphere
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

open GoertzelV24MinimalDualFourCycleClassification
open GoertzelV24DualPathTransversal GoertzelV24DualCycleSeparator

include sph g five uniq in
theorem diagonal
    {first middle last other : AmbientFace
      (Finset.univ : Finset (OrbitFace D.toRotationSystem))}
    (hfirstMiddle :
      (interiorDualGraph (orbitFaceBoundary D.toRotationSystem) Finset.univ).Adj first middle)
    (hmiddleLast :
      (interiorDualGraph (orbitFaceBoundary D.toRotationSystem) Finset.univ).Adj middle last)
    (hfirstOther :
      (interiorDualGraph (orbitFaceBoundary D.toRotationSystem) Finset.univ).Adj first other)
    (hotherLast :
      (interiorDualGraph (orbitFaceBoundary D.toRotationSystem) Finset.univ).Adj other last)
    (hnotFirstLast : ¬
      (interiorDualGraph (orbitFaceBoundary D.toRotationSystem) Finset.univ).Adj first last)
    (hfirstNeLast : first ≠ last)
    (hotherNeMiddle : other ≠ middle) :
    (interiorDualGraph (orbitFaceBoundary D.toRotationSystem) Finset.univ).Adj middle other := by
  let walk := dualFourCycleWalk D hfirstMiddle hmiddleLast
    hotherLast.symm hfirstOther.symm
  have hcycle : walk.IsCycle := by
    exact dualFourCycleWalk_isCycle D hfirstMiddle hmiddleLast
      hotherLast.symm hfirstOther.symm hfirstNeLast hotherNeMiddle.symm
  have two := BridgelessSphericalCubicMapData.orbitFacesTwoSided _ sph
  have hdelete :
      ¬ (G.deleteEdges
        (GoertzelV24DualCycleSeparator.dualWalkPrimalCut D
          uniq walk)).Connected := by
    exact
      GoertzelV24DualCycleSeparator.not_connected_deleteEdges_dualWalkPrimalCut_of_isCycle
        D two
        (orbitFaceInteriorDual_connected D.toRotationSystem
          sph.spherical.cubic sph.primalConnected
          sph.vertexRotationCyclic)
        g.conn sph.spherical
        uniq walk hcycle
  rcases
      exists_primalCut_adjacent_pair_collar_with_opposite_walk_chord_of_isCycle_of_length_eq_four
        D
        (fun v => (SimpleGraph.degree_instance_independent v _ _).trans (g.cubic v)) g.conn five
        sph.vertexRotationCyclic
        two
        uniq walk hcycle
        (by simp [walk]) hdelete with
    ⟨_component, _insideFirst, _insideSecond, _hneInside, _hsupp,
      _hadjInside, _hboundary, _hfirstBoundary, _hsecondBoundary,
      _internalEdge, leftFace, rightFace, step, _hinternalEdge,
      _hinternalNotRemoved, _hleftBoundary, _hrightBoundary, hchord,
      hleftPosition, hrightPosition⟩
  rcases (SimpleGraph.Walk.isChord_sym2Mk.1 hchord) with
    ⟨hleftRight, _hnotEdge, _hleftSupport, _hrightSupport⟩
  have hstepLt : step.val < 4 := by
    simpa [walk] using step.isLt
  have hrotateTwice :
      (finRotate walk.length (finRotate walk.length step)).val =
        (step.val + 2) % 4 := by
    simp only [finRotate_apply, Fin.val_add, Fin.val_one']
    simp [walk]
  interval_cases hstep : step.val
  · have hleft : leftFace = first := by
      simpa [walk, dualFourCycleWalk, hstep] using hleftPosition.symm
    have hright : rightFace = last := by
      rw [hrotateTwice] at hrightPosition
      simpa [walk, dualFourCycleWalk, hstep] using hrightPosition.symm
    exact (hnotFirstLast (hleft ▸ hright ▸ hleftRight)).elim
  · have hleft : leftFace = middle := by
      simpa [walk, dualFourCycleWalk, hstep] using hleftPosition.symm
    have hright : rightFace = other := by
      rw [hrotateTwice] at hrightPosition
      simpa [walk, dualFourCycleWalk, hstep] using hrightPosition.symm
    simpa [hleft, hright] using hleftRight
  · have hleft : leftFace = last := by
      simpa [walk, dualFourCycleWalk, hstep] using hleftPosition.symm
    have hright : rightFace = first := by
      rw [hrotateTwice] at hrightPosition
      simpa [walk, dualFourCycleWalk, hstep] using hrightPosition.symm
    exact (hnotFirstLast (hleft ▸ hright ▸ hleftRight.symm)).elim
  · have hleft : leftFace = other := by
      simpa [walk, dualFourCycleWalk, hstep] using hleftPosition.symm
    have hright : rightFace = middle := by
      rw [hrotateTwice] at hrightPosition
      simpa [walk, dualFourCycleWalk, hstep] using hrightPosition.symm
    simpa [hleft, hright] using hleftRight.symm

include g five uniq in
theorem chord {a b c d : OrbitFace D.toRotationSystem}
    (ab : (dual D sph).Adj a b)
    (bc : (dual D sph).Adj b c)
    (cd : (dual D sph).Adj c d)
    (da : (dual D sph).Adj d a)
    (ac : a ≠ c) (bd : b ≠ d) :
    (dual D sph).Adj a c ∨
      (dual D sph).Adj b d := by
  classical
  by_cases h : (dual D sph).Adj a c
  · exact Or.inl h
  right
  apply (ActualDualRotation.dual_adj_iff D.toRotationSystem
    (BridgelessSphericalCubicMapData.orbitFacesTwoSided _ sph)).mpr
  apply diagonal D sph uniq g five
    ((ActualDualRotation.dual_adj_iff _ _).mp ab)
    ((ActualDualRotation.dual_adj_iff _ _).mp bc)
    ((ActualDualRotation.dual_adj_iff _ _).mp da.symm)
    ((ActualDualRotation.dual_adj_iff _ _).mp cd.symm)
  · exact fun hadj => h ((ActualDualRotation.dual_adj_iff _ _).mpr hadj)
  · exact fun eq => ac (congrArg Subtype.val eq)
  · exact fun eq => bd (congrArg Subtype.val eq.symm)

end Flood

end
end FourColor.Augment.Local.Port.Height
