import MettapediaFourColor.LocalPortBeltColour
import MettapediaFourColor.LocalPortCirculationNative

/-!
# Strict improvement at an alternating hub

The source location comes from the two outer triangles at a five.
Use a one-zero flow only after the location has been selected.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Triple
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {H : SimpleGraph (Face D)} (a : ReadsGraph D H) (g : Geometry G)
  (singles : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
  {S B : Face D → Prop} {e : H.Dart}

include sphere a g singles

variable [H.LocallyFinite] {R : Data H} (atlas : Atlas R)
  {s : V → F2} {U : Finset V} (state : Narrow G s U)

include atlas state

theorem Belt.gain {o : Face D} (f : Belt R o) : ∃ v, Better G s v := by
  obtain ⟨_,ok⟩ := f.colour atlas (entry_at sphere a g singles)
  exact gain_of_tait g state (a.colour sphere g ok)

end
end FourColor.Augment.Local.Port.Dual.Moment.Triple

namespace FourColor.Augment.Local.Port.Dual.Moment.Native
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open MinimalExceptionalEmbedding (graph rotation)
open FourColor.Augment.Local.Port.Wheel.Native ExceptionalCoreOrientation

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance beltNeighbours {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) := Fintype.ofFinite _

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sm : GraphBackedVertexMinimalTaitCounterexample D)
  {k : ℕ} [NeZero k] {z : Fin k → Face D} {x y h : Face D}


open EvenWheelBoundaryReading
open GoertzelV24OrbitFaceCyclicOrder
local instance beltFaces : Fintype (OrbitFace D.toRotationSystem) := Fintype.ofFinite _
local instance beltEq : DecidableEq (OrbitFace D.toRotationSystem) := Classical.typeDecidableEq _

theorem no_belt (o : Face D) : ¬ Triple.Belt (rotation D sm) o := by
  intro f
  obtain ⟨p,ok⟩ := f.colour (atlas D sm) (fun w => supply D sm w.adj)
  exact impossible D sm p ok

end
end FourColor.Augment.Local.Port.Dual.Moment.Native
