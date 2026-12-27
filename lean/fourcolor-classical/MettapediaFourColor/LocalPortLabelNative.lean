import MettapediaFourColor.LocalPortLabelGain
import MettapediaFourColor.LocalPortRegionSupply
import MettapediaFourColor.LocalPortMomentNative

/-!
# A single use of minimality for the whole family of sides

This alternative to colouring the recovered graph directly is
specific to the reference minimal counterexample. No smaller-map
hypothesis is added to the narrow-state theorem.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Islands.Sides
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

theorem excluded {marks : Face (original A small pt) → Prop}
    {x : Face (original A small pt)}
    (hit : pins (ReferenceEvenWheelExclusion.dualGraph A small pt) marks x)
    (test : Rim (ReferenceEvenWheelExclusion.dualGraph A small pt) marks ∨
      Fork (ReferenceEvenWheelExclusion.dualGraph A small pt) marks) : False := by
  let D := original A small pt
  let sm := native A small pt
  obtain ⟨p,u⟩ := contract (Wheel.Native.geometry D sm)
    (EvenWheelExteriorConnected.ambient_connected D sm) (Region.supply A small pt) test hit
  exact Moment.Native.impossible D sm p u

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Islands.Sides
