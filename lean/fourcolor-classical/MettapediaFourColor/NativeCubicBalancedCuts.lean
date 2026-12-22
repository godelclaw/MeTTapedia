import MettapediaFourColor.NativeCubicMinimumShore
import MettapediaFourColor.NativeCubicCyclicFive

/-!
# A joint cut-curvature criterion for native cyclic-five connectivity

Inner source faces need only have length at least five. The upper
condition is a joint budget on the actual faces touched by a minimum
cut. This separates geometric inward peeling from a pointwise upper
bound of six on every face.
-/
namespace FourColor.NativeCubicBalancedCuts

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness GoertzelV24TwoEdgeCutMinimality
open GoertzelV24CubicSmallBoundaryCycle GoertzelV24DeletedEdgeTrail
open GoertzelV24FourEdgeCutRetainedBridge GoertzelV24CyclicExactCutConnectedSides
open L0NativeMinimumPerimeter NativeShorePlanePatch NativeShoreGraphPatch
open InducedShoreRotation GoertzelV24FaceOrbitIncidence
open GoertzelV24RotationCutDartDecomposition
open NativeCubicMinimumShore
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (data : Data G)

local instance graphEdges : Fintype G.edgeSet := G.fintypeEdgeSet

theorem inner_lower (side : Set V) (boundary : BoundaryCycle data side)
    (reference : BoundaryDart data.toRotationSystem (· ∈ side))
    (periods : ∀ d, 5 ≤ (data.toRotationSystem.faceOrbit d).card) :
    ∀ face ∈ PlanePatchCurvature.innerFaces (patchData data side boundary).toRotationSystem,
      5 ≤ (orbitFaceDarts (patchData data side boundary).toRotationSystem face).card := by
  let : DecidableEq (OrbitFace (patchData data side boundary).toRotationSystem) :=
    orbitFaceDecidableEq _
  intro face member
  obtain ⟨d,rfl⟩ := exists_dartOrbitFace_eq (patchData data side boundary).toRotationSystem face
  rw [orbitFaceDarts_dartOrbitFace_eq_faceOrbit]
  have different := (Finset.mem_erase.mp member).1
  change dartOrbitFace (inducedData data side boundary.outer).toRotationSystem d ≠
    dartOrbitFace (inducedData data side boundary.outer).toRotationSystem boundary.root at different
  change 5 ≤ ((inducedData data side boundary.outer).toRotationSystem.faceOrbit d).card
  rw [ShoreInnerFaceTransport.boundary_induced_face_length data side boundary reference d different]
  exact periods _

variable (sphere : BridgelessSphericalCubicMapData data.toRotationSystem)

include sphere in
theorem patches (lower : CyclicEdgeConnectivityAtLeast G 3)
    (periods : ∀ d, 5 ≤ (data.toRotationSystem.faceOrbit d).card)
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
        left.walk.length + right.walk.length ≤ ∑ face ∈ CyclicCutFaceBudget.faces data cut,
          ((orbitFaceDarts data.toRotationSystem face).card - 2) := by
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
  have leftPatch := graph_patch data _ left noLeft
    (patch data _ left sphere inside uniqueLeft)
  have rightPatch := graph_patch data _ right noRight
    (patch data _ right sphere outside uniqueRight)
  have leftPeriods := inner_lower data _ left port periods
  have rightPeriods := inner_lower data _ right opposite periods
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
  exact ⟨left,right,leftPatch,rightPatch,leftPeriods,rightPeriods,
    leftCount,rightCount,comparison⟩

include sphere in
theorem no_small_cut (lower : CyclicEdgeConnectivityAtLeast G 3)
    (periods : ∀ d, 5 ≤ (data.toRotationSystem.faceOrbit d).card)
    (balanced : ∀ cut : SmallCyclicEdgeCut G,
      (∀ other : SmallCyclicEdgeCut G, cut.edgeCut.card ≤ other.edgeCut.card) →
      (∑ face ∈ CyclicCutFaceBudget.faces data cut,
        ((orbitFaceDarts data.toRotationSystem face).card - 2)) ≤ 4 * cut.edgeCut.card)
    (given : SmallCyclicEdgeCut G) : False := by
  obtain ⟨cut,minimum,shoreMinimum⟩ := NativeCyclicFive.minimum_width_shore given
  obtain ⟨left,right,leftPatch,rightPatch,leftLower,rightLower,leftCount,rightCount,budget⟩ :=
    patches data sphere lower periods cut minimum
  have budget := budget.trans (balanced cut minimum)
  by_cases leftShort : left.walk.length ≤ 2*cut.edgeCut.card
  · obtain ⟨smaller,edgeBudget,width,strictShore⟩ :=
      PlanePatchInwardCut.smaller_cut data {v | cut.side v} left leftPatch leftLower
        cut.houtside_cycle cut.edgeCut.card leftCount cut.card_le_four leftShort
    have sameWidth : smaller.edgeCut.card = cut.edgeCut.card :=
      Nat.le_antisymm width (minimum smaller)
    have lowerShore := shoreMinimum smaller sameWidth
    have sameCard : Nat.card ({v | cut.side v} : Set V) = Nat.card {v : V // cut.side v} :=
      Nat.card_congr (Equiv.refl _)
    omega
  · have rightShort : right.walk.length < 2*cut.edgeCut.card := by omega
    have opposite : HasCycleOnSide G (fun v => v ∉ ({v | ¬ cut.side v} : Set V)) :=
      HasCycleOnSide.mono (fun _ inside => not_not_intro inside) cut.hinside_cycle
    obtain ⟨smaller,edgeBudget,width,strictShore⟩ :=
      PlanePatchInwardCut.smaller_cut data {v | ¬ cut.side v} right rightPatch rightLower
        opposite cut.edgeCut.card rightCount cut.card_le_four rightShort.le
    have lowerWidth := minimum smaller
    omega

include sphere in
theorem cyclic_five (lower : CyclicEdgeConnectivityAtLeast G 3)
    (periods : ∀ d, 5 ≤ (data.toRotationSystem.faceOrbit d).card)
    (balanced : ∀ cut : SmallCyclicEdgeCut G,
      (∀ other : SmallCyclicEdgeCut G, cut.edgeCut.card ≤ other.edgeCut.card) →
      (∑ face ∈ CyclicCutFaceBudget.faces data cut,
        ((orbitFaceDarts data.toRotationSystem face).card - 2)) ≤ 4 * cut.edgeCut.card) :
    CyclicallyFiveEdgeConnected G := by
  intro cut
  exact (no_small_cut data sphere lower periods balanced cut).elim

end
end FourColor.NativeCubicBalancedCuts
