import MettapediaFourColor.TwoTipTipCapComplete
import MettapediaFourColor.FourCycleGeometricGluing

/-!
# Repeated actual extras supply a complete two-shore continuation

The source geometry selects its induced four-cycle and actual face-side
cut. Both diagonals on both shores give complete colourings by the native
and source-return continuations. Ordered disk Kempe closure selects shared
boundary witnesses and reconstructs the whole input. Neither independent
marginal choices nor a favourable compatibility hypothesis is assumed.
The two strict parent induction hypotheses remain explicit.
-/
namespace FourColor.TwoTipRepeatedExtraContinuation

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (N : TwoTipFourRecognition.Form G)
  (shared : TwoTipRepeatedExtraCut.extra N = TwoTipRepeatedExtraCut.otherExtra N)
  (positive : 1 ≤ N.k) (proper : N.k ≤ 3)

include shared positive proper in
theorem colourable {W F : Type}
    [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
    (parent : RotationSystem.{0, 0, 0} W F) (size : Nat.card G.Dart ≤ Nat.card parent.D)
    (smaller : NativeTwoSeamContinuation.Smaller parent)
    (sources : NativeSourceReturnFrontier.SourceSmaller parent) : G.Colorable 4 := by
  let C := TwoTipRepeatedExtraShores.cycle N shared positive proper
  obtain ⟨side,cut,reverse,_leftDisk,_rightDisk,_leftSize,_rightSize⟩ :=
    TwoTipRepeatedExtraDisks.supplied N shared positive proper
  obtain ⟨a02,ha02⟩ := TwoTipHubCapAdmission.shore_with_hub_inequality N shared positive proper
    side cut parent size smaller
  obtain ⟨a13,ha13⟩ := TwoTipTipCapComplete.shore_with_tip_inequality N shared positive proper
    side cut parent size smaller sources
  obtain ⟨b02,hb02⟩ := TwoTipHubCapAdmission.shore_with_hub_inequality N shared positive proper
    (fun f => ¬ side f) reverse parent size smaller
  obtain ⟨b13,hb13⟩ := TwoTipTipCapComplete.shore_with_tip_inequality N shared positive proper
    (fun f => ¬ side f) reverse parent size smaller sources
  let palette : Fin 4 ↪ Color :=
    (Fintype.equivFinOfCardEq (by decide : Fintype.card Color = 4)).symm.toEmbedding
  let left := G.induce
    (CycleFaceShores.left N.rotation (InducedFourCycleShores.walk C) side : Set V)
  let right := G.induce
    (CycleFaceShores.left N.rotation (InducedFourCycleShores.walk C) (fun f => ¬ side f) : Set V)
  exact FourCycleGeometricGluing.colourable N.rotation N.sphere C side cut
    (left.recolorOfEmbedding palette a02) (left.recolorOfEmbedding palette a13)
    (right.recolorOfEmbedding palette b02) (right.recolorOfEmbedding palette b13)
    (fun same => ha02 (palette.injective same))
    (fun same => ha13 (palette.injective same))
    (fun same => hb02 (palette.injective same))
    (fun same => hb13 (palette.injective same))

end
end FourColor.TwoTipRepeatedExtraContinuation
