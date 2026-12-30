import MettapediaFourColor.StraightHexTurnResidual
import MettapediaFourColor.StraightAngleFinish

/-!
# Euler and the last equality case at the native obstruction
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

/-- A proof for larger capacities may assume all the restrictions
already supplied by the intrinsic pentagon and triple arguments. -/
def AngleRemaining (lower : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
    (six : CubicDualInternallySixConnected G), 20 ≤ Fintype.card V → ∀ g : Geometry G,
    (∀ i j, G.Adj i j → ∃ f, Single G i j f) →
    ContourSupply (Port.Height.Flood.turn D sph (unique_edges D sph g six.1)) →
    LockedMarks D sph → LockedTriples D sph → Persistent D sph →
    TwoFree (dual D sph) →
    480 ≤ Angle.capacity (dual D sph) (LargeFaces (dual D sph)) →
    lower ≤ (LargeFaces (dual D sph)).card →
    ∀ r U, Residual G (FourColor.Augment.Local.around D) r U → ∃ q, Better G r q

theorem angle_remaining (k : ℕ)
    (bound : k ≤ 12 ∨ (k = 13 ∧ Angle.Endgame)) :
    ResidualGain ↔ AngleRemaining k := by
  rw [persist_iff, untiled_iff]
  constructor
  · intro step _ _ _ G _ D sph six size g all geom marks triple joint free _ _
    exact step G D sph six size g all geom marks triple joint free
  intro step _ _ _ G _ D sph six size g all geom marks triple joint free r U state
  by_contra fail
  have req := angle_required D sph g six (erase_single D sph g all)
    (fun h => fail (gain_of_tait g state.narrow h))
  have card := Angle.max_capacity (dual D sph) (LargeFaces (dual D sph))
  apply fail
  apply step G D sph six size g all geom marks triple joint free req _ r U state
  rcases bound with lo|⟨rfl,lib⟩
  · omega
  by_contra h
  exact fail (twelve_gain D sph g six lib all state.narrow (by omega))

theorem drawing_of_angles (lib : Angle.Endgame) (step : AngleRemaining 13)
    {W : Type*} [Finite W] {K : SimpleGraph W} (d : PlaneDrawing K) : K.Colorable 4 :=
  drawing_of_onePair (onePair_of_residual
    ((angle_remaining _ (.inr ⟨rfl,lib⟩)).mpr step)) d

end
end Sphere
end FourColor.Augment.Local.Straight
