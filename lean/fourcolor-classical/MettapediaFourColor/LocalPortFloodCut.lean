import MettapediaFourColor.LocalPortFloodSides

/-!
# An induced pentagon supplies an actual cyclic cut and a shore of size five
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

open GoertzelV24FramedDualCycleExactBoundary

include six in
theorem exists_small_shore :
    ∃ cut : ExactSizedCyclicEdgeCut G 5,
      cut.edgeCut = removed D sph uniq C ∧
      (G.induce {v | cut.side v}).Connected ∧
      (G.induce {v | ¬ cut.side v}).Connected ∧ Nat.card {v // cut.side v} = 5 := by
  classical
  have regular : G.IsRegularOfDegree 3 :=
    fun v => (degree_instance_independent v _ _).trans
      ((D.toRotationSystem_isCubic_iff.mp sph.spherical.cubic) v)
  have connected : G.Connected := by
    simpa only [GoertzelV24SimpleGraphFaceDualConnectedness.rotationPrimalGraph_toRotationSystem_eq]
      using sph.primalConnected
  obtain ⟨component, exactBoundary, inside, outside⟩ :=
    exists_component_exactBoundary_connectedSides_of_dualCycle
      D (BridgelessSphericalCubicMapData.orbitFacesTwoSided _ sph)
      (orbitFaceInteriorDual_connected D.toRotationSystem sph.spherical.cubic
        sph.primalConnected sph.vertexRotationCyclic)
      connected sph.spherical.euler uniq
      (walk D sph C) (walk_cycle D sph C)
  let side : V → Prop := fun v => v ∈ component.supp
  have boundary : crossingEdgeFinset G side = removed D sph uniq C := by
    unfold removed
    rw [← exactBoundary]
    ext e
    exact (mem_crossingEdgeFinset_iff side e).trans
      (GoertzelV24FiniteDeletionCyclicCut.mem_componentCrossingEdges_iff _ _ e).symm
  have opposite : crossingEdgeFinset G (fun v => ¬ side v) = removed D sph uniq C := by
    rw [crossingEdgeFinset_compl, boundary]
  have lower := five_le_side D sph uniq C side boundary
  have lowerOpp := five_le_side D sph uniq C (fun v => ¬ side v) opposite
  have cycles (s : V → Prop) (h : crossingEdgeFinset G s = removed D sph uniq C)
      (lower : 5 ≤ Nat.card {v // s v}) : HasCycleOnSide G s := by
    have size : Nat.card (CrossingSideDart G s) = 5 := by
      rw [Nat.card_eq_fintype_card,
        ← card_crossingEdgeFinset_eq_card_crossingSideDart, h, removed_card]
    apply CyclicFiveBoundary.hasCycle_of_boundary_card_lt_card_add_two
      (fun v => (degree_instance_independent v _ _).trans (regular v)) s
    · apply Fintype.card_pos_iff.mp
      rw [← Nat.card_eq_fintype_card]
      omega
    · simpa only [← Nat.card_eq_fintype_card] using
        (show Nat.card (CrossingSideDart G s) < Nat.card {v // s v} + 2 by omega)
  let cut : ExactSizedCyclicEdgeCut G 5 :=
    { edgeCut := removed D sph uniq C
      side := side
      hcut_eq := fun e => by rw [← boundary, mem_crossingEdgeFinset_iff]
      hcard_eq := removed_card D sph uniq C
      hinside_cycle := cycles side boundary lower
      houtside_cycle := cycles (fun v => ¬ side v) opposite lowerOpp }
  have size_eq (k : ExactSizedCyclicEdgeCut G 5) :
      (exactCutVertexSide k).card = Nat.card {v // k.side v} := by
    simp [exactCutVertexSide, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rcases six.2 cut with small | small
  · exact ⟨cut, rfl, inside, outside, le_antisymm ((size_eq cut).symm.le.trans small) lower⟩
  · refine ⟨cut.compl, rfl, outside, ?_,
    le_antisymm ((size_eq cut.compl).symm.le.trans small) lowerOpp⟩
    change (G.induce {v | ¬¬ side v}).Connected
    have sets : {v : V | ¬¬ side v} = {v : V | side v} := by
      ext v
      exact not_not
    rw [sets]
    exact inside

end Flood

end
end FourColor.Augment.Local.Port.Height
