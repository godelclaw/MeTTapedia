import MettapediaFourColor.LocalPortFloodSoleLargeColour

/-!
# Residual gain only needs maps with two distinct large faces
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

def TwoLargeRemaining : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (data : Data H) (sphere : BridgelessSphericalCubicMapData data.toRotationSystem),
    CubicDualInternallySixConnected H → 20 ≤ Fintype.card W → Geometry H →
    (∀ i j, H.Adj i j → ∃ f, FourColor.Augment.Local.Single H i j f) →
    TwoLarge data sphere →
    ∀ r U, Residual H (FourColor.Augment.Local.around data) r U → ∃ q, Better H r q

theorem two_large_iff : ResidualGain ↔ TwoLargeRemaining := by
  constructor
  · intro gain W _ _ H _ data sphere internal count geom all _ r U state
    exact gain H data sphere internal count geom all r U state
  intro rest W _ _ H _ data sphere internal count geom all r U state
  by_cases many : TwoLarge data sphere
  · exact rest H data sphere internal count geom all many r U state
  exact gain_of_tait geom state.narrow (at_most_one_large data sphere geom internal many)

theorem onePair_of_two_large (h : TwoLargeRemaining) : OnePair :=
  onePair_of_residual (two_large_iff.mpr h)

end Flood

end
end FourColor.Augment.Local.Port.Height
