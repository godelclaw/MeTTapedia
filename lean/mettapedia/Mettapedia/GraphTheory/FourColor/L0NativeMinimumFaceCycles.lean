import Mettapedia.GraphTheory.FourColor.InducedShoreRotation
import Mettapedia.GraphTheory.FourColor.L0NativeCyclicShoreGeometry

/-! # Facial cycles independently supplied on both native minimum shores

The original native assumptions supply the minimum cyclic cut and both
connected bridge-free induced shores. Their actual edge-deletion paths
now supply the retained rotation's bridge-free property. Each induced graph
therefore inherits its literal first-return cyclic order and canonical
simple facial cycles. No extra embedding, bridge-free shore or successful
colouring choice is assumed. Identifying the all-cut-port boundary and
constructing an inward cut remain open.
-/

namespace Mettapedia.GraphTheory.FourColor.L0NativeMinimumFaceCycles

open _root_.SimpleGraph SimpleGraphDartRotation
open GoertzelV24OpenTangleComposition GoertzelV24PortTangleGluing
open L0SewnCircuitCount L0ShoreBoundary
open GoertzelV24FaceDualConnectedness GoertzelV24TwoEdgeCutMinimality
open GoertzelV24FaceOrbitIncidence GoertzelV24OrbitFaceTwoSided
open GoertzelV24OrbitFaceWalk GoertzelV24FourEdgeCutRetainedBridge
open GoertzelV24RotationSystemPrimalGraphBacking

noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    (O : OpenTangleData V I (Fin 6))

local instance sourceAdj : DecidableRel (rotationPrimalGraph (source O)).Adj := Classical.decRel _
local instance sourceEdges : Fintype (rotationPrimalGraph (source O)).edgeSet :=
  (rotationPrimalGraph (source O)).fintypeEdgeSet

abbrev sourceData (simple : Function.Injective (source O).endpoints) :=
  graphData (source O) simple

/-- Both sides of the same independently supplied minimum have actual
canonical facial cycles in their original induced graph, with ordered
darts and full edge support. The outer dart is independently supplied by
an existing cycle rather than by a future successful repair. -/
theorem minimum_face_cycles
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
          OrbitFacesTwoSided (InducedShoreRotation.inducedData
            (sourceData O simple) side outer).toRotationSystem ∧
          ∀ root : ((rotationPrimalGraph (source O)).induce side).Dart,
            ∃ p : ((rotationPrimalGraph (source O)).induce side).Walk root.fst root.fst,
              p.IsCycle ∧ p.darts = faceOrbitDarts
                (InducedShoreRotation.inducedData (sourceData O simple) side outer) root ∧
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
  refine ⟨cut, minimum, size, ?_⟩
  intro side which
  rcases which with rfl | rfl
  · obtain ⟨outer⟩ := InducedShoreRotation.exists_outer_of_cycle data
      {v | cut.side v} cut.hinside_cycle
    exact ⟨outer, InducedShoreRotation.induced_two_sided data _ outer backed inside
      cut.hinside_cycle insidePaths', fun root =>
        InducedShoreRotation.rooted_cycle data _ outer backed inside
          cut.hinside_cycle insidePaths' root⟩
  · obtain ⟨outer⟩ := InducedShoreRotation.exists_outer_of_cycle data
      {v | ¬ cut.side v} cut.houtside_cycle
    exact ⟨outer, InducedShoreRotation.induced_two_sided data _ outer backed outside
      cut.houtside_cycle outsidePaths, fun root =>
        InducedShoreRotation.rooted_cycle data _ outer backed outside
          cut.houtside_cycle outsidePaths root⟩

end
end Mettapedia.GraphTheory.FourColor.L0NativeMinimumFaceCycles
