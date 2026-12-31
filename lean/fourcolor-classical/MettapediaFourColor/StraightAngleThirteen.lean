import MettapediaFourColor.StraightAngleResidual
import MettapediaFourColor.AngleCircleComplete

/-!
# The remaining escape problem starts at thirteen large faces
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

theorem thirteen_iff : ResidualGain ↔ AngleRemaining 13 :=
  angle_remaining 13 (.inr ⟨rfl,Angle.Circle.endgame⟩)

theorem fourColor_of_thirteen (step : AngleRemaining 13) : FourColorTheorem :=
  fourColor_of_residual (thirteen_iff.mpr step)

theorem drawing_of_thirteen (step : AngleRemaining 13)
    {W : Type*} [Finite W] {K : SimpleGraph W} (d : PlaneDrawing K) : K.Colorable 4 :=
  drawing_of_residual (thirteen_iff.mpr step) d

end
end Sphere
end FourColor.Augment.Local.Straight
