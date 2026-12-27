import MettapediaFourColor.StraightRecognize
import MettapediaFourColor.LocalPortRegionSupply
import MettapediaFourColor.LocalPortMomentNative

/-!
# No straight return of the specified form in a least counterexample

Apply planar minimality only to the simultaneous contraction.
-/
namespace FourColor.Augment.Local.Straight
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence ReferenceEvenWheelExclusion
open MinimalExceptionalEmbedding (rotation)
open EvenWheelBoundaryReading (Index petal)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
local instance (A : Type*) : DecidableEq A := Classical.typeDecidableEq A
local instance {W : Type*} (H : SimpleGraph W) : DecidableRel H.Adj := Classical.decRel _
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) := Fintype.ofFinite _

variable {B : Type} [Fintype B] [DecidableEq B] (A : Hypermap B)
  (small : A.MinimalCounterExample) (pt : B)

local instance : Fintype (OrbitFace (original A small pt).toRotationSystem) := Fintype.ofFinite _

theorem excluded {n : ℕ} (v : ℕ → OrbitFace (original A small pt).toRotationSystem) :
    ¬ Run (ReferenceEvenWheelExclusion.dualGraph A small pt) n v := by
  intro u
  let D := original A small pt
  let sm := native A small pt
  obtain ⟨f,_⟩ := u.colour (Port.Wheel.Native.geometry D sm)
    (EvenWheelExteriorConnected.ambient_connected D sm) (Port.Region.supply A small pt)
  exact Port.Dual.Moment.Native.impossible D sm f (fun _ _ h => f.valid h)

end
end FourColor.Augment.Local.Straight
