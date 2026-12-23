import MettapediaFourColor.LocalPortProjection
import MettapediaFourColor.ReferenceEvenWheelExclusion

/-!
# An odd wheel in the reference induction

Contract the pentagon, its five hexagonal neighbours and the five
hats. The existing geometric descent for matched wheels does not
require evenness. The reconstruction here uses the common quotient
colouring, with exchanges on the exterior in the alternating case.
-/
namespace FourColor.Augment.Local.Port.Dual.Crown.Native
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24MinimalFaceIntersections
open MinimalExceptionalEmbedding (graph rotation cyclic triangular triangle_facial)
open EvenWheelBoundaryReading (Index)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) := Fintype.ofFinite _

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sm : GraphBackedVertexMinimalTaitCounterexample D)
  (d : (graph D sm).Dart) (five : (graph D sm).degree d.fst = 0 + 5)
  (six : ∀ i : Index 0, (graph D sm).degree (EvenWheelIndependentHats.petal D sm d i) = 6)

open GoertzelV24SimpleGraphTaitBridge
local instance : Fintype (OrbitFace D.toRotationSystem) := Fintype.ofFinite _

theorem smaller :
    Hypermap.PlanarBridgelessPlainPrecubic
      (EvenWheelDartCarrier.carrier D sm d five ∅ (profile D sm d six)).dual ∧
    ¬ Hypermap.FourColorable
      (EvenWheelDartCarrier.carrier D sm d five ∅ (profile D sm d six)).dual ∧
    Nat.card (EvenWheelCarrierConnected.Dart D sm d five ∅ (profile D sm d six)) <
      Nat.card (graph D sm).Dart := by
  have admissible := EvenWheelCarrierRepair.smaller_admissible D sm d five ∅
    (profile D sm d six) (fun _ h => (Finset.notMem_empty _ h).elim)
  refine ⟨admissible.1,?_,admissible.2⟩
  rintro ⟨k,proper⟩
  have exact_nodes := (EvenWheelCarrierPlanar.planar_and_faithful D sm d five ∅
    (profile D sm d six) (fun _ h => (Finset.notMem_empty _ h).elim)).2
  let C := QuotientDartColoring.coloring (rotation D sm) (triangular D sm)
    (projection D sm d five six)
    (EvenWheelCarrierConnected.label_surjective D sm d five ∅ (profile D sm d six))
    (fun a b same => (exact_nodes a b).mpr same) k ((Hypermap.coloring_dual_iff k).mp proper)
  exact graphBackedVertexMinimalTaitCounterexample_not_graphTaitColorable
    D sm (restore D sm d five six C)

end
end FourColor.Augment.Local.Port.Dual.Crown.Native

namespace FourColor.Augment.Local.Port.Dual.Crown
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence ReferenceEvenWheelExclusion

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

/-- A pentagon of the minimal sphere cannot have five hexagonal neighbours.
The descent hypothesis is the reference induction over all smaller maps. -/
theorem exclude (v : Face (original A small pt)) (five : (dualGraph A small pt).degree v = 5)
    (six : ∀ w, (dualGraph A small pt).Adj v w → (dualGraph A small pt).degree w = 6) :
    False := by
  obtain ⟨w,h⟩ := (SimpleGraph.degree_pos_iff_exists_adj
    (G := dualGraph A small pt) (v := v)).mp (by rw [five]; decide)
  let d : (dualGraph A small pt).Dart := ⟨(v,w),h⟩
  obtain ⟨good,bad,strict⟩ := Native.smaller (original A small pt) (native A small pt) d five
    (fun i => six _ (EvenWheelBoundaryReading.petal_adjacent
      (MinimalExceptionalEmbedding.rotation (original A small pt) (native A small pt)) d i))
  exact bad (small.minimal _ good (strict.trans_eq (dart_count A small pt)))

theorem contact (v : Face (original A small pt))
    (five : (dualGraph A small pt).degree v = 5) :
    ∃ w, (dualGraph A small pt).Adj v w ∧ (dualGraph A small pt).degree w ≠ 6 := by
  by_contra! h
  exact exclude A small pt v five h

end
end FourColor.Augment.Local.Port.Dual.Crown
