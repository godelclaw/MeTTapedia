import MettapediaFourColor.LocalPortFloodFourthCrowns

/-!
# Residual gain with concentrated or paired large faces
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

def FourthRemaining : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (data : Data H) (sphere : BridgelessSphericalCubicMapData data.toRotationSystem),
    CubicDualInternallySixConnected H → 20 ≤ Fintype.card W → Geometry H →
    (∀ i j, H.Adj i j → ∃ f, FourColor.Augment.Local.Single H i j f) →
    CrownsSplit data sphere → CrownsMultiple data sphere → CrownsAnchored data sphere →
    CrownsPivot data sphere → CrownsTied data sphere → CrownsJoined data sphere →
    CrownsBelt data sphere → CrownsRays data sphere → CrownsFourth data sphere →
    ∀ r U, Residual H (FourColor.Augment.Local.around data) r U → ∃ q, Better H r q

theorem fourth_remaining_iff : ResidualGain ↔ FourthRemaining := by
  constructor
  · intro gain W _ _ H _ data sphere internal count geom all _ _ _ _ _ _ _ _ _ r U state
    exact gain H data sphere internal count geom all r U state
  intro rest
  apply rays_remaining_iff.mpr
  intro W _ _ H _ data sphere internal count geom all split mult anchored pivot tied
    joined layers rays r U state
  by_contra no
  apply no
  exact rest H data sphere internal count geom all split mult anchored pivot tied joined layers rays
    (fourth_crowns data sphere geom internal (wheel_fields data sphere geom all)
      (fun t => no (gain_of_tait geom state.narrow t))) r U state

theorem onePair_of_fourth (h : FourthRemaining) : OnePair :=
  onePair_of_residual (fourth_remaining_iff.mpr h)

end Flood

end
end FourColor.Augment.Local.Port.Height
