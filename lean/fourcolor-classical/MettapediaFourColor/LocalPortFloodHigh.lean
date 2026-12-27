import MettapediaFourColor.LocalPortFloodComplete

/-!
# Restrict the remaining gain assertion to maps with a face of size at least seven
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

def HighRemaining : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (data : Data H), BridgelessSphericalCubicMapData data.toRotationSystem →
    CubicDualInternallySixConnected H → 20 ≤ Fintype.card W → Geometry H →
    (∀ i j, H.Adj i j → ∃ f, FourColor.Augment.Local.Single H i j f) →
    (∃ i, 7 ≤ ShortFaces.size data.toRotationSystem i) →
    ∀ r U, Residual H (FourColor.Augment.Local.around data) r U → ∃ q, Better H r q


theorem high_iff : ResidualGain ↔ HighRemaining := by
  constructor
  · intro gain W _ _ H _ data sphere internal count geom all _ r U state
    exact gain H data sphere internal count geom all r U state
  intro rest W _ _ H _ data sphere internal count geom all r U state
  by_cases low : ∀ i, ShortFaces.size data.toRotationSystem i ≤ 6
  · exact five_six_gain data sphere geom internal low state.narrow
  push Not at low
  obtain ⟨i,hi⟩ := low
  exact rest H data sphere internal count geom all ⟨i,hi⟩ r U state

theorem onePair_of_high (rest : HighRemaining) : OnePair :=
  onePair_of_residual (high_iff.mpr rest)

end Flood

end
end FourColor.Augment.Local.Port.Height
