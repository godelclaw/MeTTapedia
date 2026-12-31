import MettapediaFourColor.HexBeltNative
import MettapediaFourColor.HexBeltSeparate
import MettapediaFourColor.LocalMinimalInput

/-!
# Exclusion by twelve vertices and twenty-four positive adjacencies
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.HexBelt
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open SimpleGraphDartRotation GoertzelV24TwoEdgeCutMinimality

theorem integral {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : Data G} {H : SimpleGraph (Face D)}
    (sphere : BridgelessSphericalCubicMapData D.toRotationSystem) (g : Geometry G)
    (read : ReadsGraph D H) : Contour.Integrates H := by
  have eq : H = Outside D (fun _ => False) := by
    ext x y
    constructor
    · intro e
      obtain ⟨d,a,b⟩ := (read _ _).mp e
      exact ⟨e.ne,d,fun h => h.1,a,b⟩
    rintro ⟨_,d,_,a,b⟩
    exact (read _ _).mpr ⟨d,a,b⟩
  rw [eq]
  exact Contour.exterior sphere g (fun _ _ h => h.elim)

open GoertzelV24FaceOrbitIncidence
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

theorem excluded {X Y : Fin 6 → OrbitFace (original A small pt).toRotationSystem}
    (s : Track (dualGraph A small pt) X Y) : False := by
  let D := original A small pt
  let sm := native A small pt
  have read : ReadsGraph D (dualGraph A small pt) := fun _ _ => Iff.rfl
  obtain ⟨_,h⟩ := s.separate (Wheel.Native.geometry D sm)
    (integral sm.toBridgelessSphericalCubicMapData (geometry_of_minimal D sm) read)
  exact exclude A small pt h

end
end FourColor.Augment.Local.Port.Dual.Moment.HexBelt
