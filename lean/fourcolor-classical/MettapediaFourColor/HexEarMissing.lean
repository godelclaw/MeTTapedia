import MettapediaFourColor.HexEarAutomatic
import MettapediaFourColor.ShoreNative

/-!
# A local restriction on every sufficiently deep sliding hexagon
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.HexEar
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open SimpleGraphDartRotation GoertzelV24FaceOrbitIncidence
open ReferenceEvenWheelExclusion (original native dualGraph dart_count)
open MinimalExceptionalEmbedding (rotation)
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
local instance (A : Type*) : DecidableEq A := Classical.typeDecidableEq A
local instance {W : Type*} (H : SimpleGraph W) : DecidableRel H.Adj := Classical.decRel _

local instance {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) := Fintype.ofFinite _

variable {B : Type} [Fintype B] [DecidableEq B] (A : Hypermap B)
  (small : A.MinimalCounterExample) (pt : B)

local instance : Fintype (OrbitFace (original A small pt).toRotationSystem) :=
  Fintype.ofFinite _


variable {S T : Set (OrbitFace (original A small pt).toRotationSystem)}
  {X Y : Fin 6 → OrbitFace (original A small pt).toRotationSystem}

/-- No connectivity, pole model or successful choice is an input.
If each side has at least three vertices off its own rim, then on one
side the opposite position cannot see two interior neighbours. -/
theorem narrow (e : Seam (dualGraph A small pt) S T X Y)
    (a : 3 ≤ S.ncard) (b : 3 ≤ T.ncard) :
    ¬ Wide (dualGraph A small pt) S X 3 ∨ ¬ Wide (dualGraph A small pt) T Y 3 := by
  have g := Wheel.Native.geometry (original A small pt) (native A small pt)
  have conn := EvenWheelExteriorConnected.ambient_connected
    (original A small pt) (native A small pt)
  exact or_iff_not_imp_left.mpr fun u v =>
    excluded A small pt e (e.deep g conn a (not_not.mp u)) (e.flip.deep g conn b v)

end
end FourColor.Augment.Local.Port.Dual.Moment.HexEar
