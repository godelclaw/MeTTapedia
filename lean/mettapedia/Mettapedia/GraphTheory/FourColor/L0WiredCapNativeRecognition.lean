import Mettapedia.GraphTheory.FourColor.L0WiredCapNative

/-! # Face-conditioned supply and repair in the actual native exterior

On the stated internal-six domain, actual facial periods and one proper
source field supply the complete occurrence. Its original path exterior
then admits the uniform joint exchange. Supplying these face readings in
every trapped native class remains an independent coverage question.
-/
namespace Mettapedia.GraphTheory.FourColor.L0WiredCapNativeRecognition

open _root_.SimpleGraph SimpleGraphDartRotation
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24OrbitFaceCurvatureBulk GoertzelV24OrbitFaceTwoSided
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open L0WiredCapTrace L0WiredCapDecomposition
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (data : Data G) (root : G.Dart)
  (cubic : PhysicalForkCodeFaces.Cubic3 data.toRotationSystem)
local instance recognitionEdgeDecidableEq : DecidableEq G.edgeSet := Subtype.instDecidableEq

/-- The source hypotheses contain no occurrence, boundary matching or
successful next colouring. The conclusion retains the actual native shore
and every original port through its full repair history. -/
theorem face_readings_supply_native_selection
    (C : data.toRotationSystem.EdgeColoring Color)
    (tait : data.toRotationSystem.IsTaitEdgeColoring C) (readings : FaceReadings data root C)
    (triangles : PartialCubicDartSeparation.Realization.TriangleFree (G := G))
    (squares : PartialCubicDartSeparation.Realization.FourCycleFree (G := G))
    (regular : G.IsRegularOfDegree 3) (internal : CubicDualInternallySixConnected G)
    (space : 17 ≤ Fintype.card V)
    (sphere : OrbitSphericalCubicMapData data.toRotationSystem)
    (two : OrbitFacesTwoSided data.toRotationSystem) (connected : G.Connected)
    (rotation : VertexRotationCyclic data.toRotationSystem)
    (dual : (interiorDualGraph (orbitFaceBoundary data.toRotationSystem)
      (Finset.univ : Finset (OrbitFace data.toRotationSystem))).Connected) :
    ∃ closing : Closings data root, ∃ injective : Function.Injective (vertex data root),
      ∃ exposed : ∀ p : PartialCubicDartSeparation.Realization.Unpaired (P := diagram),
        ¬ (realization data root cubic closing).imageSide
          ((realization data root cubic closing).dart p.val).snd,
      ∀ (c : Coloring (native data root cubic closing injective exposed)), IsProper c →
        (∀ i, c.color (L0WiredCapNative.capDart data root cubic closing injective exposed
          (L0WiredCapTangle.representative (L0WiredCapSource.boundaryEdge i))) =
            L0WiredCapSource.alternating i) →
        FullereneL0ColourContract.OldExtension
          (L0RimCoclosure.orderedWord (L0WiredCapNative.order data root cubic closing injective exposed) c)
          ![purple,blue,red] →
        ∃ d : Coloring (native data root cubic closing injective exposed),
          PortTangleKempeHistory.History (native data root cubic closing injective exposed) c d ∧
            IsProper d ∧ L0RimCoclosure.Ready
              (L0RimCoclosure.orderedWord (L0WiredCapNative.order data root cubic closing injective exposed) d) := by
  obtain ⟨closing,injective,exposed⟩ := face_geometry_internal_six data root cubic C tait readings
    triangles squares regular internal space
  refine ⟨closing,injective,exposed,?_⟩
  intro c proper alternating path
  exact L0WiredCapNative.reaches_ready data root cubic closing injective exposed sphere two connected
    rotation regular internal.1 space dual c proper alternating path

end
end Mettapedia.GraphTheory.FourColor.L0WiredCapNativeRecognition
