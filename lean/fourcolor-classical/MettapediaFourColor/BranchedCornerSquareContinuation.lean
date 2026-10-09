import MettapediaFourColor.BranchedCornerSourceRepair
import Mettapedia.GraphTheory.FourColor.GoertzelV24FacialSquareReconstruction

/-!
# A square continuation of the branched-corner repair

When the five-vertex replacement has a valid facial-square smoothing, every
colouring of that second smaller map first lifts through the square and then
feeds the physical branched-corner repair. Both operations use the same
intermediate colouring. The square and its geometric validity are hypotheses;
independent constructor supply and subsequent induction remain separate.
-/

namespace FourColor.BranchedCornerSquareContinuation

open Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation
open GoertzelV24OrbitFaceCurvatureBulk GoertzelV24OrbitFaceTwoSided
open GoertzelV24TwoEdgeCutMinimality GoertzelV24WeightedOrbitFaceCorridor
open GoertzelV24MinimalFaceSize GoertzelV24CubicSmallBoundaryCycle
open GoertzelV24DeletedRegionRotationSplice GoertzelV24RetainedVertexRotationSplice
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24OpenTangleComposition GoertzelV24OpenTangleComposition.OpenTangleData
open PortTangleKempeHistory

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

local instance continuationEdgeFintype : Fintype G.edgeSet := SimpleGraph.fintypeEdgeSet G
local instance continuationEdgeDecidableEq : DecidableEq G.edgeSet := Subtype.instDecidableEq

variable (rotation : Data G) (root : G.Dart) (hfaces : MixedDiamond.FaceLengths rotation root)
  (h : BridgelessSphericalCubicMapData rotation.toRotationSystem)
  (hminimum : OrbitFaceMinimumFive rotation.toRotationSystem)
  (hinternal : CubicDualInternallySixConnected G)

local notation "S" => MixedDiamondPatch.Tangle.FaceReduction.smaller
  rotation root hfaces h hminimum hinternal
local notation "F" => BranchedCornerSourceRepair.field
  rotation root hfaces h hminimum hinternal

/-- The second colour input supplies a single intermediate witness, used by
both the square readback and the original-map physical reconstruction. -/
theorem every_second_input
    (htwo : OrbitFacesTwoSided rotation.toRotationSystem)
    (Q : @RotationSystem.FacialSquareData _ _)
    (hQ : Q.WellFormed (S)) (hdist : Q.LocalEdgesDistinct)
    (side : SquareReductionSide) (hroot : Q.RootRetained (S))
    (hseam : Q.SeamEndpointsDistinct (S) hQ hdist side)
    (c : (Q.reductionRotationSystem (S) hQ hdist side hroot hseam).EdgeColoring
      Mettapedia.GraphTheory.FourColor.Color)
    (hc : (Q.reductionRotationSystem (S) hQ hdist side hroot hseam).IsTaitEdgeColoring c) :
    ∃ (middle : (S).EdgeColoring Mettapedia.GraphTheory.FourColor.Color)
      (initial final : PortTangle.Coloring (F))
      (result : rotation.toRotationSystem.EdgeColoring Mettapedia.GraphTheory.FourColor.Color),
      (S).IsTaitEdgeColoring middle ∧
      (∀ (d : (S).D) (hk : deletedRegionKeep Q.deletedCorners ((S).vertOf d)),
        middle ((S).edgeOf d) =
          c (Q.reductionEdgeOfDart (S) hQ hdist side hroot hseam d hk)) ∧
      IsProper initial ∧
      (∀ d, initial.color d = middle ((S).edgeOf (composeDartEquiv (.inl d)))) ∧
      History (F) initial final ∧ IsProper final ∧
      rotation.toRotationSystem.IsTaitEdgeColoring result ∧
      ∀ d, result (rotation.toRotationSystem.edgeOf
        (BranchedCornerSourceRepair.sourceDart rotation root hfaces h hminimum hinternal d)) =
          final.color d := by
  obtain ⟨middle, hm, squareReadback⟩ :=
    GoertzelV24FacialSquareReconstruction.every_smaller_input
      (S) Q hQ hdist side hroot hseam c hc
  obtain ⟨initial, final, result, hi, restriction, history, hf, hr, readback⟩ :=
    BranchedCornerSourceRepair.every_smaller_input
      rotation root hfaces h hminimum hinternal htwo middle hm
  exact ⟨middle, initial, final, result, hm, squareReadback, hi,
    restriction, history, hf, hr, readback⟩

end
end FourColor.BranchedCornerSquareContinuation
