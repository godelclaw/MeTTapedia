import MettapediaFourColor.LocalPortWheelRule
import MettapediaFourColor.LocalPortRegionPair

/-!
# Supply of colourings on simultaneous smaller disk contractions
-/
namespace FourColor.Augment.Local.Port.Region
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

theorem supply : Region.Supply (dualGraph A small pt) := by
  let D := original A small pt
  let sm := native A small pt
  let geo := Wheel.Native.geometry D sm
  have sph := TriangularRotationSphere.of_curvature (rotation D sm) geo.triangular
    (EvenWheelExteriorConnected.ambient_connected D sm) geo.cyclic
    (ReferenceSixStarSupply.curvature A small pt)
  intro W finite q disks d shrinks
  obtain ⟨good,strict,project⟩ :=
    contract (rotation D sm) geo.triangular q sph disks d shrinks
  exact project (small.minimal _ good (strict.trans_eq (dart_count A small pt)))

end
end FourColor.Augment.Local.Port.Region
