import MettapediaFourColor.NativeCubicBalancedCuts
import MettapediaFourColor.ExactFiveMatching
import MettapediaFourColor.ExactCutFaceBudget
import MettapediaFourColor.FivePortInteriorDensity

/-!
# Actual five-port patches under a joint facial budget

The local inner-face hypothesis is a lower bound of five. Cyclic-five
connectivity supplies matching ports and connected shores. A joint bound
on touched faces is kept explicit; no upper bound on every source face
is assumed. The results concern geometry and do not assert colourability.
-/
namespace FourColor.BalancedFiveShore

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24TwoEdgeCutMinimality
open GoertzelV24CubicSmallBoundaryCycle GoertzelV24CyclicExactCutConnectedSides
open GoertzelV24DeletedRegionRotationSplice GoertzelV24ComplementaryRegionBoundaryOrder
open GoertzelV24RotationCutDartDecomposition
open L0NativeMinimumPerimeter NativeShorePlanePatch NativeShoreGraphPatch
open InducedShoreRotation PlanePatchCurvature
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (data : Data G)
  (sphere : BridgelessSphericalCubicMapData data.toRotationSystem)
  (cyclic : CyclicallyFiveEdgeConnected G)

local instance graphEdges : Fintype G.edgeSet := G.fintypeEdgeSet

theorem port_count (cut : ExactSizedCyclicEdgeCut G 5) :
    Nat.card (BoundaryDart data.toRotationSystem cut.side) = 5 := by
  have count := GraphShoreIncidenceCount.edgeBoundary_card data {v | cut.side v}
  have edges : GraphShoreIncidenceCount.edgeBoundary data {v | cut.side v} = cut.edgeCut := by
    ext e
    exact (GraphShoreIncidenceCount.mem_edgeBoundary data _ e).trans (cut.hcut_eq e).symm
  rw [edges,cut.hcard_eq] at count
  have same : Nat.card (BoundaryDart data.toRotationSystem {v | cut.side v}) =
      Nat.card (BoundaryDart data.toRotationSystem cut.side) := Nat.card_congr (Equiv.refl _)
  simp only [← Nat.card_eq_fintype_card] at count
  omega

include sphere cyclic in
theorem matching (cut : ExactSizedCyclicEdgeCut G 5) :
    ∀ e ∈ cut.edgeCut, ∀ f ∈ cut.edgeCut, ∀ v : V,
      v ∈ e.val → v ∈ f.val → e = f := by
  have regular : G.IsRegularOfDegree 3 := by
    intro v
    exact (G.degree_instance_independent v _ _).trans
      (NativeCubicMinimumShore.regular data sphere v)
  exact ExactFiveMatching.matching regular cyclic cut

include sphere cyclic in
theorem port_unique (cut : ExactSizedCyclicEdgeCut G 5) :
    Function.Injective (fun p : BoundaryDart data.toRotationSystem cut.side => p.val.val.fst) := by
  intro p q based
  change p.val.val.fst = q.val.val.fst at based
  have inCut (b : BoundaryDart data.toRotationSystem cut.side) :
      (⟨b.val.val.edge,b.val.val.edge_mem⟩ : G.edgeSet) ∈ cut.edgeCut := by
    apply (cut.hcut_eq _).mpr
    exact ⟨b.val.val.fst,b.val.val.snd,by simp [SimpleGraph.Dart.edge],
      by simp [SimpleGraph.Dart.edge],b.val.property,b.property⟩
  have edges := matching data sphere cyclic cut _ (inCut p) _ (inCut q) p.val.val.fst
    (Sym2.mem_mk_left _ _) (by
      change p.val.val.fst ∈ q.val.val.edge
      rw [based]
      exact Sym2.mem_mk_left _ _)
  have same : p.val.val.edge = q.val.val.edge := congrArg Subtype.val edges
  rcases (SimpleGraph.dart_edge_eq_iff _ _).mp same with forward | reverse
  · exact Subtype.ext (Subtype.ext forward)
  · have swapped : p.val.val.fst = q.val.val.snd :=
      congrArg (fun d : G.Dart => d.fst) reverse
    have forbidden : cut.side q.val.val.snd := by
      rw [← swapped]
      exact p.val.property
    exact (q.property forbidden).elim

include sphere cyclic in
theorem shore_lower (cut : ExactSizedCyclicEdgeCut G 5) : 5 ≤ Nat.card {v // cut.side v} := by
  let base : BoundaryDart data.toRotationSystem cut.side → {v // cut.side v} :=
    fun p => ⟨p.val.val.fst,p.val.property⟩
  have injective : Function.Injective base := by
    intro p q same
    exact port_unique data sphere cyclic cut (congrArg Subtype.val same)
  have count := Fintype.card_le_of_injective base injective
  have ports := port_count data cut
  simp only [← Nat.card_eq_fintype_card] at count
  omega

include sphere cyclic in
theorem boundaries (cut : ExactSizedCyclicEdgeCut G 5) :
    Nonempty (BoundaryCycle data {v | cut.side v}) ∧
      Nonempty (BoundaryCycle data {v | ¬ cut.side v}) := by
  have regular : G.IsRegularOfDegree 3 := by
    intro v
    exact (G.degree_instance_independent v _ _).trans
      (NativeCubicMinimumShore.regular data sphere v)
  have shores := induce_both_sides_connected_of_exactSized
    (NativeCubicMinimumShore.connected data sphere) cyclic cut
  have matched := matching data sphere cyclic cut
  have rightPaths := MatchingFiveShoreBridge.bridge_free regular cyclic cut matched
  have leftPaths := MatchingFiveShoreBridge.bridge_free regular cyclic cut.compl matched
  have equal : {v : V | ¬ cut.compl.side v} = {v | cut.side v} := by
    ext v
    simp [ExactSizedCyclicEdgeCut.compl]
  unfold ExactCutComponent.retainedCutGraph at leftPaths rightPaths
  rw [equal] at leftPaths
  obtain ⟨leftPort⟩ := Fintype.card_pos_iff.mp
    (show 0 < Fintype.card (BoundaryDart data.toRotationSystem cut.side) by
      rw [← Nat.card_eq_fintype_card,port_count data cut]
      decide)
  obtain ⟨rightPort⟩ := Fintype.card_pos_iff.mp
    (show 0 < Fintype.card (BoundaryDart data.toRotationSystem cut.compl.side) by
      rw [← Nat.card_eq_fintype_card,port_count data cut.compl]
      decide)
  have complement : (G.induce {v | v ∉ ({v | ¬ cut.side v} : Set V)}).Connected := by
    have same : {v : V | v ∉ ({v | ¬ cut.side v} : Set V)} = {v | cut.side v} := by
      ext v
      simp
    rw [same]
    exact shores.1
  exact ⟨boundary_exists data {v | cut.side v} sphere shores.1 shores.2
      cut.hinside_cycle leftPaths leftPort,
    boundary_exists data {v | ¬ cut.side v} sphere shores.2 complement
      cut.houtside_cycle rightPaths rightPort⟩

include sphere cyclic in
theorem patch_geometry (periods : ∀ d, 5 ≤ (data.toRotationSystem.faceOrbit d).card)
    (cut : ExactSizedCyclicEdgeCut G 5) (boundary : BoundaryCycle data {v | cut.side v}) :
    Patch (patchData data _ boundary).toRotationSystem ∧
      (∀ f ∈ innerFaces (patchData data _ boundary).toRotationSystem,
        5 ≤ (orbitFaceDarts (patchData data _ boundary).toRotationSystem f).card) ∧
      (degreeTwo (patchData data _ boundary).toRotationSystem).card = 5 := by
  have shores := induce_both_sides_connected_of_exactSized
    (NativeCubicMinimumShore.connected data sphere) cyclic cut
  have unique := port_unique data sphere cyclic cut
  have noIsolated := no_isolated_of_connected_cycle {v | cut.side v}
    shores.1 cut.hinside_cycle
  have literal := NativeShorePlanePatch.patch data _ boundary sphere shores.1 unique
  have result := graph_patch data _ boundary noIsolated literal
  have count := NativeShorePlanePatch.degreeTwo_card data _ boundary sphere unique
  have graphCount := graph_degree_two_card data _ boundary noIsolated
  obtain ⟨reference⟩ := Fintype.card_pos_iff.mp
    (show 0 < Fintype.card (BoundaryDart data.toRotationSystem cut.side) by
      rw [← Nat.card_eq_fintype_card,port_count data cut]
      decide)
  have lower := NativeCubicBalancedCuts.inner_lower data _ boundary reference periods
  have shoreFintype :
      GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
        (fun v : V => v ∈ ({v | cut.side v} : Set V)) =
      (inferInstance : Fintype ({v | cut.side v} : Set V)) := Subsingleton.elim _ _
  rw [shoreFintype] at result
  rw [shoreFintype] at lower
  try rw [shoreFintype] at graphCount
  refine ⟨result,lower,?_⟩
  have ports := port_count data cut
  simp only [← Nat.card_eq_fintype_card] at count
  have same : Nat.card (BoundaryDart data.toRotationSystem {v | cut.side v}) =
      Nat.card (BoundaryDart data.toRotationSystem cut.side) := Nat.card_congr (Equiv.refl _)
  omega

include sphere cyclic in
theorem interior_cycle (periods : ∀ d, 5 ≤ (data.toRotationSystem.faceOrbit d).card)
    (cut : ExactSizedCyclicEdgeCut G 5) (boundary : BoundaryCycle data {v | cut.side v})
    (large : 6 ≤ Nat.card {v // cut.side v}) :
    HasCycleOnSide G (PlanePatchInwardCut.interiorSide data _ boundary) := by
  obtain ⟨patch,lower,ports⟩ := patch_geometry data sphere cyclic periods cut boundary
  have shoreFintype :
      GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
        (fun v : V => v ∈ ({v | cut.side v} : Set V)) =
      (inferInstance : Fintype ({v | cut.side v} : Set V)) := Subsingleton.elim _ _
  have interiorEq : PlanePatchInwardCut.interiorSide data {v | cut.side v} boundary =
      fun v => ∃ inside : v ∈ ({v | cut.side v} : Set V),
        (⟨v,inside⟩ : {v | cut.side v}) ∉
          boundaryVertices (patchData data _ boundary).toRotationSystem := by
    unfold PlanePatchInwardCut.interiorSide
    rw [shoreFintype]
  rw [interiorEq]
  have sourceDarts := boundary.darts
  rw [shoreFintype] at sourceDarts
  obtain ⟨root,away,q,cycle,allAway⟩ := FivePortInteriorDensity.has_cycle_interior
    (patchData data _ boundary) patch lower (by omega) large
      boundary.walk boundary.cycle sourceDarts
  let inclusion := (SimpleGraph.Embedding.induce (G := G) {v | cut.side v}).toHom
  refine ⟨root.val,⟨root.property,away⟩,q.map inclusion,
    cycle.map (fun _ _ same => Subtype.ext same),?_⟩
  intro v member
  have mapped : v ∈ q.support.map inclusion := q.support_map inclusion ▸ member
  obtain ⟨w,onCycle,equal⟩ := List.mem_map.mp mapped
  rw [← equal]
  exact ⟨w.property,allAway w onCycle⟩

include sphere cyclic in
theorem boundary_lower (periods : ∀ d, 5 ≤ (data.toRotationSystem.faceOrbit d).card)
    (cut : ExactSizedCyclicEdgeCut G 5) (boundary : BoundaryCycle data {v | cut.side v})
    (large : 6 ≤ Nat.card {v // cut.side v}) : 10 ≤ boundary.walk.length := by
  obtain ⟨patch,_,ports⟩ := patch_geometry data sphere cyclic periods cut boundary
  have budgetLemma := PlanePatchInwardCut.boundary_card_bound data _ boundary
  have shoreFintype :
      GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
        (fun v : V => v ∈ ({v | cut.side v} : Set V)) =
      (inferInstance : Fintype ({v | cut.side v} : Set V)) := Subsingleton.elim _ _
  rw [shoreFintype] at budgetLemma
  have budget := budgetLemma patch
  rw [ports] at budget
  have inner := interior_cycle data sphere cyclic periods cut boundary large
  have outer : HasCycleOnSide G
      (fun v => ¬ PlanePatchInwardCut.interiorSide data _ boundary v) :=
    cut.houtside_cycle.mono (fun _ outside inside => outside inside.choose)
  have lower := MatchingFiveShoreBridge.boundary_lower cyclic _ inner outer
  have edges : GraphShoreIncidenceCount.edgeBoundary data
      {v | PlanePatchInwardCut.interiorSide data _ boundary v} =
      crossingEdgeFinset G (PlanePatchInwardCut.interiorSide data _ boundary) := by
    ext e
    exact (GraphShoreIncidenceCount.mem_edgeBoundary data _ e).trans
      (mem_crossingEdgeFinset_iff _ e).symm
  rw [edges] at budget
  omega

end
end FourColor.BalancedFiveShore
