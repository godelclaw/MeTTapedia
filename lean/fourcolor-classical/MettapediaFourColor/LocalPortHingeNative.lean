import MettapediaFourColor.LocalPortHingeRead
import MettapediaFourColor.LocalPortTripleNative

/-!
# An excluded seam on a native seven

A six separating the run of three from the pair must meet a
vertex of degree at least six across its edge to the triple.
This holds on either side, with the opposite gap unrestricted.
-/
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

local instance hingeNeighbours {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) := Fintype.ofFinite _

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sm : GraphBackedVertexMinimalTaitCounterexample D)
  {k : ℕ} [NeZero k] {z : Fin k → Face D} {x y h : Face D}


open EvenWheelBoundaryReading
open GoertzelV24OrbitFaceCyclicOrder
local instance hingeFaces : Fintype (OrbitFace D.toRotationSystem) := Fintype.ofFinite _
local instance hingeEq : DecidableEq (OrbitFace D.toRotationSystem) := Classical.typeDecidableEq _

open FourColor.Augment.Local.Port.Wheel

theorem outer_seam (d : (graph D sm).Dart) (deg : (graph D sm).degree d.fst = 7)
    (run : ∀ k : Fin 7, k.val < 3 ∨ k = 4 ∨ k = 5 →
      (graph D sm).degree (petal (n := 2) (rotation D sm) d k) = 5)
    (i j : Fin 7) (side : i = 3 ∧ j = 3 ∨ i = 6 ∧ j = 0)
    (six : (graph D sm).degree (petal (n := 2) (rotation D sm) d i) = 6) :
    6 ≤ (graph D sm).degree (Fan.before (n := 2) (geometry D sm) d deg j) := by
  by_contra small
  have min : 5 ≤ (graph D sm).degree (Fan.before (n := 2) (geometry D sm) d deg j) :=
    (geometry D sm).minimum_degree (Fan.before (n := 2) (geometry D sm) d deg j)
  have low : (graph D sm).degree (Fan.before (n := 2) (geometry D sm) d deg j) = 5 := by omega
  have order := Triple.read_order (geometry D sm) d deg
  have disk := rim_disk D sm order (by decide +kernel)
  obtain ⟨_,start⟩ := supply D sm (petal_adjacent (n := 2) (rotation D sm) d 1)
  obtain ⟨p,_,ok⟩ := Triple.relay_colour (atlas D sm) d deg disk run i j side six low start
  exact impossible D sm p ok

end
end FourColor.Augment.Local.Port.Dual.Moment.Native
