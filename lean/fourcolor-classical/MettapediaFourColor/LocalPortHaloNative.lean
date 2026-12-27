import MettapediaFourColor.LocalPortHaloGain
import MettapediaFourColor.LocalPortRegionSupply
import MettapediaFourColor.LocalPortMomentNative

/-!
# An exclusion using the smaller planar quotient

The quotient gives all pole readings at once. Finite minimality
is used only at this endpoint.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Halo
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

theorem excluded {J : Type} [Nonempty J] {L : J → Type}
    {rot : ∀ j, Equiv.Perm (L j)} {t : ∀ j, Place (L j) → Face (original A small pt)}
    (d : Pack (ReferenceEvenWheelExclusion.dualGraph A small pt) rot t) : False := by
  let D := original A small pt
  let sm := native A small pt
  obtain ⟨p,u⟩ := d.reduce (Wheel.Native.geometry D sm)
    (EvenWheelExteriorConnected.ambient_connected D sm) (Region.supply A small pt)
  exact Moment.Native.impossible D sm p u

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Halo
