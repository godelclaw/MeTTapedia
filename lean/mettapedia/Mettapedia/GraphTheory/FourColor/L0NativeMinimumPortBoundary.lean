import Mettapedia.GraphTheory.FourColor.L0NativeMinimumFaceCycles
import Mettapedia.GraphTheory.FourColor.RetainedShoreFaceReturn

/-! # One canonical boundary cycle contains every native minimum-cut port

Both shores of the same native minimum cyclic cut inherit an actual
canonical simple facial cycle containing every cut-port vertex. Connected
complementary shores supply port cofaciality; exact stub suppression
transports it to the retained induced graph. No cofaciality, bridge-free
shore or successful colouring choice is added as a premise.
-/

namespace Mettapedia.GraphTheory.FourColor.L0NativeMinimumPortBoundary

open _root_.SimpleGraph SimpleGraphDartRotation
open GoertzelV24OpenTangleComposition GoertzelV24PortTangleGluing
open L0SewnCircuitCount L0ShoreBoundary
open GoertzelV24FaceDualConnectedness GoertzelV24TwoEdgeCutMinimality
open GoertzelV24FaceOrbitIncidence GoertzelV24OrbitFaceTwoSided
open GoertzelV24OrbitFaceWalk GoertzelV24FourEdgeCutRetainedBridge
open GoertzelV24RotationSystemPrimalGraphBacking GoertzelV24RotationCutDartDecomposition
open L0NativeMinimumFaceCycles

noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    (O : OpenTangleData V I (Fin 6))

local instance sourceAdj : DecidableRel (rotationPrimalGraph (source O)).Adj := Classical.decRel _
local instance sourceEdges : Fintype (rotationPrimalGraph (source O)).edgeSet :=
  (rotationPrimalGraph (source O)).fintypeEdgeSet

/-- Independent native geometry supplies one canonical simple port-bearing
cycle on each side of the very same minimum cut. Its actual induced darts,
original port vertices and complete facial edge support are retained. -/
theorem minimum_port_boundaries
    (three : ThreeConnectedSource O (Equiv.refl (Fin 6)))
    (sphere : BridgelessSphericalCubicMapData (source O))
    (simple : Function.Injective (source O).endpoints)
    (given : SmallCyclicEdgeCut (rotationPrimalGraph (source O))) :
    ∃ cut : SmallCyclicEdgeCut (rotationPrimalGraph (source O)),
      (∀ other : SmallCyclicEdgeCut (rotationPrimalGraph (source O)),
        cut.edgeCut.card ≤ other.edgeCut.card) ∧
      (cut.edgeCut.card = 3 ∨ cut.edgeCut.card = 4) ∧
      ∀ side : Set (V ⊕ Fin 4),
        (side = {v | cut.side v} ∨ side = {v | ¬ cut.side v}) →
        ∃ outer : InducedShoreRotation.LiteralDart (sourceData O simple) side,
          ∃ root : ((rotationPrimalGraph (source O)).induce side).Dart,
            ∃ p : ((rotationPrimalGraph (source O)).induce side).Walk root.fst root.fst,
              p.IsCycle ∧ p.darts = faceOrbitDarts
                (InducedShoreRotation.inducedData (sourceData O simple) side outer) root ∧
              (∀ port : BoundaryDart (sourceData O simple).toRotationSystem (· ∈ side),
                ∃ d ∈ p.darts, d.fst.val = port.val.val.fst) ∧
              (∀ edge : ((rotationPrimalGraph (source O)).induce side).edgeSet,
                edge.val ∈ p.edges ↔ edge ∈ orbitFaceBoundary
                  (InducedShoreRotation.inducedData (sourceData O simple) side outer).toRotationSystem
                  (dartOrbitFace (InducedShoreRotation.inducedData
                    (sourceData O simple) side outer).toRotationSystem root)) := by
  obtain ⟨cut, minimum, size, inside, outside, outsidePaths, insidePaths⟩ :=
    L0NativeCyclicShoreGeometry.minimum_bridge_free_shores O three sphere simple given
  have insidePaths' : ∀ d : ((rotationPrimalGraph (source O)).induce {v | cut.side v}).Dart,
      (((rotationPrimalGraph (source O)).induce {v | cut.side v}).deleteEdges
        {d.edge}).Reachable d.fst d.snd := by
    unfold retainedCutGraph at insidePaths
    have sides : {v : V ⊕ Fin 4 | ¬ cut.compl.side v} = {v | cut.side v} := by
      ext v
      simp [SmallCyclicEdgeCut.compl]
    rw [sides] at insidePaths
    exact insidePaths
  let data := sourceData O simple
  have backed : BridgelessSphericalCubicMapData data.toRotationSystem :=
    RotationSystemExactTransport.mapClass (source O) data.toRotationSystem
      (primalDartEquiv (source O) simple) (Equiv.refl (V ⊕ Fin 4))
      (primalDartEquiv_alpha (source O) simple) (fun _ => rfl)
      (primalDartEquiv_rho (source O) simple) sphere
  have positive : 0 < cut.edgeCut.card := by rcases size with h | h <;> omega
  have portInside := RetainedShoreFaceReturn.cut_ports_nonempty data cut positive
  have portOutside := RetainedShoreFaceReturn.cut_ports_nonempty data cut.compl positive
  refine ⟨cut, minimum, size, ?_⟩
  intro side which
  rcases which with rfl | rfl
  · obtain ⟨outer⟩ := InducedShoreRotation.exists_outer_of_cycle data
      {v | cut.side v} cut.hinside_cycle
    obtain ⟨reference⟩ := portInside
    exact ⟨outer, RetainedShoreFaceReturn.port_boundary_cycle data _ outer backed inside outside
      cut.hinside_cycle insidePaths' reference⟩
  · obtain ⟨outer⟩ := InducedShoreRotation.exists_outer_of_cycle data
      {v | ¬ cut.side v} cut.houtside_cycle
    obtain ⟨reference⟩ := portOutside
    have complement :
        ((rotationPrimalGraph (source O)).induce {v | v ∉ ({v | ¬ cut.side v} : Set (V ⊕ Fin 4))}).Connected := by
      have sides : {v : V ⊕ Fin 4 | v ∉ ({v | ¬ cut.side v} : Set (V ⊕ Fin 4))} =
          {v | cut.side v} := by ext v; simp
      rw [sides]
      exact inside
    exact ⟨outer, RetainedShoreFaceReturn.port_boundary_cycle data _ outer backed outside complement
      cut.houtside_cycle outsidePaths reference⟩

end
end Mettapedia.GraphTheory.FourColor.L0NativeMinimumPortBoundary
