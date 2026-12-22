import Mettapedia.GraphTheory.FourColor.PlanePatchInwardCut
import Mettapedia.GraphTheory.FourColor.NativeCyclicFive

/-!
# Minimum cyclic shores for an arbitrary native cubic sphere

The shore construction does not depend on a distinguished tangle. Actual
cubic spherical geometry and a cyclic-three lower bound supply the two
connected bridge-free shores, their literal outer cycles, inherited inner
facial periods and joint perimeter bound. No colouring or counterexample
minimality is used.
-/
namespace FourColor.NativeCubicMinimumShore

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness GoertzelV24TwoEdgeCutMinimality
open GoertzelV24CubicSmallBoundaryCycle GoertzelV24DeletedEdgeTrail
open GoertzelV24FourEdgeCutRetainedBridge GoertzelV24CyclicExactCutConnectedSides
open L0NativeMinimumPerimeter NativeShorePlanePatch NativeShoreGraphPatch
open InducedShoreRotation
open GoertzelV24FaceOrbitIncidence
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (data : Data G)
  (sphere : BridgelessSphericalCubicMapData data.toRotationSystem)

local instance graphEdges : Fintype G.edgeSet := G.fintypeEdgeSet

include data sphere

theorem connected : G.Connected := by
  simpa only [GoertzelV24SimpleGraphFaceDualConnectedness.rotationPrimalGraph_toRotationSystem_eq]
    using sphere.primalConnected

theorem regular : G.IsRegularOfDegree 3 := by
  intro v
  exact (degree_instance_independent v _ _).trans
    ((data.toRotationSystem_isCubic_iff.mp sphere.spherical.cubic) v)

theorem incident_degree (v : V) : (incidentEdgeFinset G v).card = 3 :=
  GoertzelV24SimpleGraphTaitBridge.incidentEdgeFinset_card_eq_three_of_toRotationSystem_isCubic
    data sphere.spherical.cubic v

theorem shore_paths (lower : CyclicEdgeConnectivityAtLeast G 3)
    (cut : SmallCyclicEdgeCut G)
    (minimum : ∀ other : SmallCyclicEdgeCut G, cut.edgeCut.card ≤ other.edgeCut.card) :
    (G.induce {v | cut.side v}).Connected ∧
      (G.induce {v | ¬ cut.side v}).Connected ∧
      (∀ d : (retainedCutGraph G cut).Dart,
        ((retainedCutGraph G cut).deleteEdges {d.edge}).Reachable d.fst d.snd) ∧
      (∀ d : (retainedCutGraph G cut.compl).Dart,
        ((retainedCutGraph G cut.compl).deleteEdges {d.edge}).Reachable d.fst d.snd) := by
  have shores := induce_both_sides_connected_of_card_eq
    (connected data sphere) (show CyclicEdgeConnectivityAtLeast G cut.edgeCut.card from minimum)
    cut rfl
  exact ⟨shores.1,shores.2,
    CyclicMinimumShoreBridge.shore_bridge_free data (regular data sphere)
      (incident_degree data sphere) cut minimum (lower cut) sphere.edgeBridgeFree,
    CyclicMinimumShoreBridge.shore_bridge_free data (regular data sphere)
      (incident_degree data sphere) cut.compl minimum (lower cut) sphere.edgeBridgeFree⟩

/-- The complete boundaries and their inherited inner faces are derived on
the original graph, with the exact original cut retained. -/
theorem patches (lower : CyclicEdgeConnectivityAtLeast G 3)
    (periods : ∀ d, (data.toRotationSystem.faceOrbit d).card = 5 ∨
      (data.toRotationSystem.faceOrbit d).card = 6)
    (cut : SmallCyclicEdgeCut G)
    (minimum : ∀ other : SmallCyclicEdgeCut G, cut.edgeCut.card ≤ other.edgeCut.card) :
    ∃ left : BoundaryCycle data {v | cut.side v},
      ∃ right : BoundaryCycle data {v | ¬ cut.side v},
        PlanePatchCurvature.Patch (patchData data _ left).toRotationSystem ∧
        PlanePatchCurvature.Patch (patchData data _ right).toRotationSystem ∧
        (∀ f ∈ PlanePatchCurvature.innerFaces (patchData data _ left).toRotationSystem,
          5 ≤ (orbitFaceDarts (patchData data _ left).toRotationSystem f).card) ∧
        (∀ f ∈ PlanePatchCurvature.innerFaces (patchData data _ right).toRotationSystem,
          5 ≤ (orbitFaceDarts (patchData data _ right).toRotationSystem f).card) ∧
        (PlanePatchCurvature.degreeTwo (patchData data _ left).toRotationSystem).card =
          cut.edgeCut.card ∧
        (PlanePatchCurvature.degreeTwo (patchData data _ right).toRotationSystem).card =
          cut.edgeCut.card ∧
        left.walk.length + right.walk.length ≤ 4*cut.edgeCut.card := by
  obtain ⟨inside,outside,outsidePaths,insidePaths⟩ := shore_paths data sphere lower cut minimum
  have insidePaths' : ∀ d : (G.induce {v | cut.side v}).Dart,
      ((G.induce {v | cut.side v}).deleteEdges {d.edge}).Reachable d.fst d.snd := by
    unfold retainedCutGraph at insidePaths
    have same : {v : V | ¬ cut.compl.side v} = {v | cut.side v} := by
      ext v
      simp [SmallCyclicEdgeCut.compl]
    rw [same] at insidePaths
    exact insidePaths
  obtain ⟨port⟩ := RetainedShoreFaceReturn.cut_ports_nonempty data cut (by
    have := lower cut
    omega)
  obtain ⟨opposite⟩ := RetainedShoreFaceReturn.cut_ports_nonempty data cut.compl (by
    have := lower cut.compl
    omega)
  obtain ⟨left⟩ := boundary_exists data {v | cut.side v} sphere inside outside
    cut.hinside_cycle insidePaths' port
  have complement : (G.induce {v | v ∉ ({v | ¬ cut.side v} : Set V)}).Connected := by
    have same : {v : V | v ∉ ({v | ¬ cut.side v} : Set V)} = {v | cut.side v} := by
      ext v
      simp
    rw [same]
    exact inside
  obtain ⟨right⟩ := boundary_exists data {v | ¬ cut.side v} sphere outside complement
    cut.houtside_cycle outsidePaths opposite
  have uniqueLeft := cut_port_unique data sphere cut minimum
  have uniqueRight := cut_port_unique data sphere cut.compl minimum
  have noLeft := no_isolated_of_connected_cycle {v | cut.side v} inside cut.hinside_cycle
  have noRight := no_isolated_of_connected_cycle {v | ¬ cut.side v} outside cut.houtside_cycle
  have leftPatch := graph_patch data _ left noLeft (patch data _ left sphere inside uniqueLeft)
  have rightPatch := graph_patch data _ right noRight (patch data _ right sphere outside uniqueRight)
  have leftPeriods := graph_inner_periods data _ left
    (ShoreInnerFaceTransport.inner_pentahex_of_source data _ left port periods)
  have rightPeriods := graph_inner_periods data _ right
    (ShoreInnerFaceTransport.inner_pentahex_of_source data _ right opposite periods)
  have leftCount : (PlanePatchCurvature.degreeTwo (patchData data _ left).toRotationSystem).card =
      cut.edgeCut.card :=
    (graph_degree_two_card data _ left noLeft).trans
      ((degreeTwo_card data _ left sphere uniqueLeft).trans
        ((Fintype.card_congr (Equiv.refl _)).trans (cut_ports_card data cut)))
  have rightCount : (PlanePatchCurvature.degreeTwo (patchData data _ right).toRotationSystem).card =
      cut.edgeCut.card :=
    (graph_degree_two_card data _ right noRight).trans
      ((degreeTwo_card data _ right sphere uniqueRight).trans
        ((Fintype.card_congr (Equiv.refl _)).trans (cut_ports_card data cut.compl)))
  have comparison := CappedPortFaceIncidence.cut_port_dart_budget data sphere cut
    inside outside port opposite
  have leftLength : left.walk.length = Fintype.card
      (CappedPortFaceIncidence.PortFaceInternal data.toRotationSystem cut.side port) :=
    (left.length_eq data _ port).trans (Fintype.card_congr (Equiv.refl _))
  have rightLength : right.walk.length = Fintype.card
      (CappedPortFaceIncidence.PortFaceInternal data.toRotationSystem (fun v => ¬ cut.side v)
        opposite) :=
    (right.length_eq data _ opposite).trans (Fintype.card_congr (Equiv.refl _))
  rw [← leftLength,← rightLength] at comparison
  have two := GoertzelV24BridgelessFaceTwoSided.orbitFacesTwoSided_of_edgeBridgeFree
    data.toRotationSystem sphere.spherical sphere.primalConnected sphere.vertexRotationCyclic
    sphere.edgeBridgeFree
  have lengthBound (d) : (data.toRotationSystem.faceOrbit d).card ≤ 6 := by
    rcases periods d with five | six <;> omega
  have budget := (CyclicCutFaceBudget.perimeter_budget data sphere two lengthBound
    cut inside outside).2.2
  refine ⟨left,right,leftPatch,rightPatch,?_,?_,leftCount,rightCount,comparison.trans budget⟩
  · intro f member
    rcases leftPeriods f member with five | six <;> omega
  · intro f member
    rcases rightPeriods f member with five | six <;> omega

end
end FourColor.NativeCubicMinimumShore
