import MettapediaFourColor.LocalSupportGate
import MettapediaFourColor.StraightAngleResidual

/-!
# The locked case after allowing both binary returns
-/
namespace FourColor.Augment.Local.Straight
namespace Sphere
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
open SimpleGraphDartRotation ExceptionalCoreOrientation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24FaceDualConnectedness GoertzelV24BridgelessFaceTwoSided
open Port Port.Dual Port.Dual.Moment Port.Height.Flood Port.Wheel.Parallel
attribute [local instance] Classical.propDecidable perimeterNeighbours
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10


open Surround Pay


open Port.Dual.Moment.Phase.Support

/-- All the earlier native restrictions remain available. On each
oriented edge the actual two faces also supply a joint trial. -/
def SupportRemaining : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
    (six : CubicDualInternallySixConnected G), 20 ≤ Fintype.card V → ∀ g : Geometry G,
    (∀ i j, G.Adj i j → ∃ f, Single G i j f) →
    ContourSupply (Port.Height.Flood.turn D sph (unique_edges D sph g six.1)) →
    LockedMarks D sph → LockedTriples D sph → Persistent D sph →
    TwoFree (dual D sph) →
    480 ≤ Angle.capacity (dual D sph) (LargeFaces (dual D sph)) →
    12 ≤ (LargeFaces (dual D sph)).card →
    (∀ d : G.Dart, Pressure G d.fst d.snd) →
    (∀ (d : G.Dart) (F H : SimpleGraph V), Partner G F H d.fst d.snd →
      ∃ i, Saturated F H (paint F H (rimBit D (left D d)) (rimBit D (left D d.symm))) i) →
    ∀ r U, Residual G (FourColor.Augment.Local.around D) r U → ∃ q, Better G r q

theorem support_iff : ResidualGain ↔ SupportRemaining := by
  constructor
  · intro step _ _ _ G _ D sph six size g all _ _ _ _ _ _ _ _ _
    exact step G D sph six size g all
  intro step
  apply (angle_remaining 12 (.inl le_rfl)).mpr
  intro _ _ _ G _ D sph six size g all geom marks triple joint free cap card r U st
  by_contra fail
  have locked (d : G.Dart) : Pressure G d.fst d.snd :=
    Port.Dual.Moment.Phase.Support.obstruction g (all _ _ d.adj)
      (fun t => fail (gain_of_tait g st.narrow t))
  exact fail (step G D sph six size g all geom marks triple joint free cap card locked
    (fun d _ _ a => (facial_pressure D sph g six.1 d (locked d) a).2) r U st)

theorem fourColor_of_support (step : SupportRemaining) : FourColorTheorem :=
  fourColor_of_residual (support_iff.mpr step)

theorem drawing_of_support (step : SupportRemaining)
    {W : Type*} [Finite W] {K : SimpleGraph W} (d : PlaneDrawing K) : K.Colorable 4 :=
  drawing_of_residual (support_iff.mpr step) d

end
end Sphere
end FourColor.Augment.Local.Straight
