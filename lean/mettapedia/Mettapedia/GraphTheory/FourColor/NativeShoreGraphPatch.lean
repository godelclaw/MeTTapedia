import Mettapedia.GraphTheory.FourColor.NativeShorePlanePatch
import Mettapedia.GraphTheory.FourColor.PlanePatchExactTransport

/-! # Native shore patches in their original induced simple graphs

The literal first-return patch and the original induced graph have the
same actual darts, vertices and boundary face. Exact transport retains
the plane patch and its degree-two count without imposing cubicity on
the retained graph. The native minimum supplies all representation guards.
-/

namespace Mettapedia.GraphTheory.FourColor.NativeShoreGraphPatch

open _root_.SimpleGraph SimpleGraphDartRotation InducedShoreRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24RotationCutDartDecomposition GoertzelV24OrbitFaceWalk
open PlanePatchCurvature L0NativeMinimumPerimeter NativeShorePlanePatch

noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
    (data : Data G) (side : Set V)

local instance graphEdges : Fintype G.edgeSet := G.fintypeEdgeSet

/-- Only the induced graph's outer flag changes to the actual port face. -/
def patchData (boundary : BoundaryCycle data side) : Data (G.induce side) :=
  { inducedData data side boundary.outer with outer := boundary.root }

theorem graph_patch (boundary : BoundaryCycle data side)
    (noIsolated : ∀ v ∈ side, ∃ w ∈ side, G.Adj v w)
    (literalPatch : Patch (patchMap data side boundary)) :
    Patch (patchData data side boundary).toRotationSystem := by
  apply PlanePatchExactTransport.patch
    (patchMap data side boundary) (patchData data side boundary).toRotationSystem
    (dartEquiv data side) (vertexEquiv data side noIsolated)
    (InducedShoreRotation.dart_alpha data side boundary.outer)
    (InducedShoreRotation.dart_vertex data side boundary.outer noIsolated)
    (InducedShoreRotation.dart_rho data side boundary.outer)
    ((dartEquiv data side).apply_symm_apply boundary.root)
  exact literalPatch

theorem graph_degree_two_card (boundary : BoundaryCycle data side)
    (noIsolated : ∀ v ∈ side, ∃ w ∈ side, G.Adj v w) :
    (degreeTwo (patchData data side boundary).toRotationSystem).card =
      (degreeTwo (patchMap data side boundary)).card :=
  (PlanePatchExactTransport.degree_two_card
    (patchMap data side boundary) (patchData data side boundary).toRotationSystem
    (dartEquiv data side) (vertexEquiv data side noIsolated)
    (InducedShoreRotation.dart_vertex data side boundary.outer noIsolated)).symm

theorem graph_inner_periods (boundary : BoundaryCycle data side)
    (periods : ShoreInnerFaceTransport.InnerPentaHex data side boundary) :
    ∀ face ∈ innerFaces (patchData data side boundary).toRotationSystem,
      (orbitFaceDarts (patchData data side boundary).toRotationSystem face).card = 5 ∨
        (orbitFaceDarts (patchData data side boundary).toRotationSystem face).card = 6 := by
  letI : DecidableEq (OrbitFace (patchData data side boundary).toRotationSystem) :=
    orbitFaceDecidableEq _
  intro face inner
  obtain ⟨d, rfl⟩ := exists_dartOrbitFace_eq (patchData data side boundary).toRotationSystem face
  rw [orbitFaceDarts_dartOrbitFace_eq_faceOrbit]
  exact periods d (Finset.mem_erase.mp inner).1

theorem graph_outer_length (boundary : BoundaryCycle data side) :
    (outerDarts (patchData data side boundary).toRotationSystem).card = boundary.walk.length := by
  have length := congrArg List.length boundary.darts
  rw [SimpleGraph.Walk.length_darts, length_faceOrbitDarts] at length
  change (orbitFaceDarts (patchData data side boundary).toRotationSystem
    (dartOrbitFace (patchData data side boundary).toRotationSystem boundary.root)).card = _
  rw [orbitFaceDarts_dartOrbitFace_eq_faceOrbit]
  exact length.symm

/-- Every original crossing incidence is based on the chosen boundary
of the actual induced graph. No interior vertex can exit the shore. -/
theorem port_base_mem_boundary (boundary : BoundaryCycle data side)
    (port : BoundaryDart data.toRotationSystem (· ∈ side)) :
    (⟨port.val.val.fst, port.val.property⟩ : side) ∈
      boundaryVertices (patchData data side boundary).toRotationSystem := by
  obtain ⟨d, member, based⟩ := boundary.ports port
  have outer : d ∈ outerDarts (patchData data side boundary).toRotationSystem := by
    apply (mem_orbitFaceDarts_iff (patchData data side boundary).toRotationSystem _ d).mpr
    apply (mem_faceOrbitDarts_iff (patchData data side boundary) boundary.root d).mp
    change d ∈ faceOrbitDarts (inducedData data side boundary.outer) boundary.root
    rw [← boundary.darts]
    exact member
  exact Finset.mem_image.mpr ⟨d, outer, Subtype.ext based⟩

section Native

open GoertzelV24OpenTangleComposition GoertzelV24PortTangleGluing
open L0SewnCircuitCount L0ShoreBoundary GoertzelV24TwoEdgeCutMinimality
open GoertzelV24CyclicExactCutConnectedSides L0NativeMinimumFaceCycles

variable {W I : Type} [Fintype W] [Fintype I] [DecidableEq W] [DecidableEq I]
    (O : OpenTangleData W I (Fin 6))

local instance sourceAdj : DecidableRel (rotationPrimalGraph (source O)).Adj := Classical.decRel _
local instance sourceEdges : Fintype (rotationPrimalGraph (source O)).edgeSet :=
  (rotationPrimalGraph (source O)).fintypeEdgeSet

/-- The same minimum supplies two actual graph-backed patches, original
inner periods, exact degree-two counts and the short-boundary alternative. -/
theorem native_minimum_graph_patches_of_minimum
    (three : ThreeConnectedSource O (Equiv.refl (Fin 6)))
    (sphere : BridgelessSphericalCubicMapData (source O))
    (simple : Function.Injective (source O).endpoints)
    (periods : ∀ d, ((source O).faceOrbit d).card = 5 ∨ ((source O).faceOrbit d).card = 6)
    (cut : SmallCyclicEdgeCut (rotationPrimalGraph (source O)))
    (minimum : ∀ other : SmallCyclicEdgeCut (rotationPrimalGraph (source O)),
      cut.edgeCut.card ≤ other.edgeCut.card) :
      (cut.edgeCut.card = 3 ∨ cut.edgeCut.card = 4) ∧
      ∃ left : BoundaryCycle (sourceData O simple) {v | cut.side v},
        ∃ right : BoundaryCycle (sourceData O simple) {v | ¬ cut.side v},
          Patch (patchData (sourceData O simple) _ left).toRotationSystem ∧
          Patch (patchData (sourceData O simple) _ right).toRotationSystem ∧
          (∀ face ∈ innerFaces (patchData (sourceData O simple) _ left).toRotationSystem,
            (orbitFaceDarts (patchData (sourceData O simple) _ left).toRotationSystem face).card = 5 ∨
              (orbitFaceDarts (patchData (sourceData O simple) _ left).toRotationSystem face).card = 6) ∧
          (∀ face ∈ innerFaces (patchData (sourceData O simple) _ right).toRotationSystem,
            (orbitFaceDarts (patchData (sourceData O simple) _ right).toRotationSystem face).card = 5 ∨
              (orbitFaceDarts (patchData (sourceData O simple) _ right).toRotationSystem face).card = 6) ∧
          (degreeTwo (patchData (sourceData O simple) _ left).toRotationSystem).card = cut.edgeCut.card ∧
          (degreeTwo (patchData (sourceData O simple) _ right).toRotationSystem).card = cut.edgeCut.card ∧
          (outerDarts (patchData (sourceData O simple) _ left).toRotationSystem).card +
            (outerDarts (patchData (sourceData O simple) _ right).toRotationSystem).card ≤ 4 * cut.edgeCut.card ∧
          ((outerDarts (patchData (sourceData O simple) _ left).toRotationSystem).card ≤ 2 * cut.edgeCut.card ∨
            (outerDarts (patchData (sourceData O simple) _ right).toRotationSystem).card ≤ 2 * cut.edgeCut.card) := by
  obtain ⟨size, left, right, leftPatch, rightPatch, leftPeriods, rightPeriods,
    leftCount, rightCount, budget, short⟩ :=
    native_minimum_patches_of_minimum O three sphere simple periods cut minimum
  let data := sourceData O simple
  have lower : CyclicEdgeConnectivityAtLeast (rotationPrimalGraph (source O)) cut.edgeCut.card := minimum
  have shores := induce_both_sides_connected_of_card_eq sphere.primalConnected lower cut rfl
  have noLeft := no_isolated_of_connected_cycle {v | cut.side v} shores.1 cut.hinside_cycle
  have noRight := no_isolated_of_connected_cycle {v | ¬ cut.side v} shores.2 cut.houtside_cycle
  refine ⟨size, left, right,
    graph_patch data _ left noLeft leftPatch, graph_patch data _ right noRight rightPatch,
    graph_inner_periods data _ left leftPeriods, graph_inner_periods data _ right rightPeriods,
    (graph_degree_two_card data _ left noLeft).trans leftCount,
    (graph_degree_two_card data _ right noRight).trans rightCount, ?_, ?_⟩
  · rw [graph_outer_length data _ left, graph_outer_length data _ right]
    exact budget
  · rcases short with short | short
    · exact Or.inl ((graph_outer_length data _ left).trans_le short)
    · exact Or.inr ((graph_outer_length data _ right).trans_le short)

/-- An arbitrary given cut supplies an edge-cardinality minimum; the
same-cut geometric theorem then retains all its observations. -/
theorem native_minimum_graph_patches
    (three : ThreeConnectedSource O (Equiv.refl (Fin 6)))
    (sphere : BridgelessSphericalCubicMapData (source O))
    (simple : Function.Injective (source O).endpoints)
    (periods : ∀ d, ((source O).faceOrbit d).card = 5 ∨ ((source O).faceOrbit d).card = 6)
    (given : SmallCyclicEdgeCut (rotationPrimalGraph (source O))) :
    ∃ cut : SmallCyclicEdgeCut (rotationPrimalGraph (source O)),
      (∀ other : SmallCyclicEdgeCut (rotationPrimalGraph (source O)),
        cut.edgeCut.card ≤ other.edgeCut.card) ∧
      (cut.edgeCut.card = 3 ∨ cut.edgeCut.card = 4) ∧
      ∃ left : BoundaryCycle (sourceData O simple) {v | cut.side v},
        ∃ right : BoundaryCycle (sourceData O simple) {v | ¬ cut.side v},
          Patch (patchData (sourceData O simple) _ left).toRotationSystem ∧
          Patch (patchData (sourceData O simple) _ right).toRotationSystem ∧
          (∀ face ∈ innerFaces (patchData (sourceData O simple) _ left).toRotationSystem,
            (orbitFaceDarts (patchData (sourceData O simple) _ left).toRotationSystem face).card = 5 ∨
              (orbitFaceDarts (patchData (sourceData O simple) _ left).toRotationSystem face).card = 6) ∧
          (∀ face ∈ innerFaces (patchData (sourceData O simple) _ right).toRotationSystem,
            (orbitFaceDarts (patchData (sourceData O simple) _ right).toRotationSystem face).card = 5 ∨
              (orbitFaceDarts (patchData (sourceData O simple) _ right).toRotationSystem face).card = 6) ∧
          (degreeTwo (patchData (sourceData O simple) _ left).toRotationSystem).card = cut.edgeCut.card ∧
          (degreeTwo (patchData (sourceData O simple) _ right).toRotationSystem).card = cut.edgeCut.card ∧
          (outerDarts (patchData (sourceData O simple) _ left).toRotationSystem).card +
            (outerDarts (patchData (sourceData O simple) _ right).toRotationSystem).card ≤ 4 * cut.edgeCut.card ∧
          ((outerDarts (patchData (sourceData O simple) _ left).toRotationSystem).card ≤ 2 * cut.edgeCut.card ∨
            (outerDarts (patchData (sourceData O simple) _ right).toRotationSystem).card ≤ 2 * cut.edgeCut.card) := by
  obtain ⟨cut, minimum, _⟩ :=
    L0NativeCyclicCutLowerBound.minimum_cut_geometry O three sphere simple given
  exact ⟨cut, minimum, native_minimum_graph_patches_of_minimum O three sphere simple periods cut minimum⟩

end Native
end
end Mettapedia.GraphTheory.FourColor.NativeShoreGraphPatch
