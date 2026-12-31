import MettapediaFourColor.TwinEarExclude
import MettapediaFourColor.HexEarDetect

/-!
# A six-cycle with two substantial interiors has no narrow site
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

open RingCut

/-- An induced six-cycle with four or more vertices on one side and
three or more on the other has at least two neighbours at every site
on the first side. The orientation and the site are arbitrary. -/
theorem wide_of_large (s : Fence (dualGraph A small pt) S T X)
    (a : 4 ≤ S.ncard) (b : 3 ≤ T.ncard) (i : Fin 6) :
    Wide (dualGraph A small pt) S X i := by
  have geo := Wheel.Native.geometry (original A small pt) (native A small pt)
  have conn := EvenWheelExteriorConnected.ambient_connected
    (original A small pt) (native A small pt)
  by_contra n
  have t : T.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨_,_,_,h,e⟩ := detect geo s conn a t i n
  exact no_deep_seam A small pt e h b

end
end FourColor.Augment.Local.Port.Dual.Moment.HexEar
