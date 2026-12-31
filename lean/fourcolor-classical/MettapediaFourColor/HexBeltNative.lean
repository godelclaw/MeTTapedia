import MettapediaFourColor.HexBeltColour

/-!
# Excluding a hexagonal belt by full planar minimality
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.HexBelt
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

variable {K : Set (OrbitFace (original A small pt).toRotationSystem)}

theorem exclude {X Y : Fin 6 → OrbitFace (original A small pt).toRotationSystem}
    (s : Belt (dualGraph A small pt) K X Y) : False := by
  let D := original A small pt
  let sm := native A small pt
  obtain ⟨_,proper⟩ := s.colour (Wheel.Native.geometry D sm)
    (EvenWheelExteriorConnected.ambient_connected D sm) (Region.supply A small pt)
  exact Shores.refuses A small pt proper

end
end FourColor.Augment.Local.Port.Dual.Moment.HexBelt
