import MettapediaFourColor.LocalPortJointWheel
import MettapediaFourColor.ReferenceEvenWheelExclusion

/-!
# Excluding paired wheels in the reference induction

The smaller carrier and its count are unchanged. The exchange on
the shared exterior is what removes the parity restriction.
-/
namespace FourColor.Augment.Local.Port.Wheel.Native
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24MinimalFaceIntersections
open MinimalExceptionalEmbedding (graph rotation cyclic triangular triangle_facial)
open FourColor.Augment.Local.Port.Dual ExceptionalCoreOrientation ExceptionalOverlap
open EvenWheelBoundaryReading (Index)
open EvenWheelNativeRepair (Exterior exterior free attach hats)
open EvenWheelIndependentHats (petal hat petal_hat_iff)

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
  {n : ℕ} (d : (graph D sm).Dart) (degree : (graph D sm).degree d.fst = n + 5)
  (pairs : Finset (Index n))
  (profile : ∀ i : Index n, (graph D sm).degree (petal D sm d i) =
    if i ∈ pairs ∨ i - 1 ∈ pairs then 5 else 6)

local instance : Fintype (OrbitFace D.toRotationSystem) := Fintype.ofFinite _

theorem smaller (disjoint : ∀ i ∈ pairs, i + 1 ∉ pairs) (used : pairs.Nonempty) :
    Hypermap.PlanarBridgelessPlainPrecubic
      (EvenWheelDartCarrier.carrier D sm d degree pairs profile).dual ∧
    ¬ Hypermap.FourColorable (EvenWheelDartCarrier.carrier D sm d degree pairs profile).dual ∧
    Nat.card (EvenWheelCarrierConnected.Dart D sm d degree pairs profile) <
      Nat.card (graph D sm).Dart := by
  have admissible := EvenWheelCarrierRepair.smaller_admissible D sm d degree pairs profile disjoint
  refine ⟨admissible.1,?_,admissible.2⟩
  rintro ⟨k,proper⟩
  have exact_nodes := (EvenWheelCarrierPlanar.planar_and_faithful D sm d degree pairs profile
    disjoint).2
  let C := QuotientDartColoring.coloring (rotation D sm) (triangular D sm)
    (EvenWheelNativeRepair.quotient D sm d degree pairs profile)
    (EvenWheelCarrierConnected.label_surjective D sm d degree pairs profile)
    (fun a b same => (exact_nodes a b).mpr same) k ((Hypermap.coloring_dual_iff k).mp proper)
  obtain ⟨full,_⟩ := reconstruct D sm d degree pairs profile disjoint used
    (.mk C (fun {_ _} edge => C.valid
      (EvenWheelNativeRepair.source_eq D sm d degree pairs profile ▸ edge)))
  apply ActualDualContract.not_colorable D sm
  refine ⟨fun e => full e.fst, ?_, ?_⟩
  · intro e same
    exact full.valid e.adj same.symm
  · intro e
    exact congrArg full ((rotation D sm).vertexRotation_fst e)

end
end FourColor.Augment.Local.Port.Wheel.Native

namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ReferenceEvenWheelExclusion EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
local instance (A : Type*) : DecidableEq A := Classical.typeDecidableEq A
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) := Fintype.ofFinite _

theorem exclude {B : Type} [Fintype B] [DecidableEq B] (A : Hypermap B)
    (small : A.MinimalCounterExample) (pt : B) {n : ℕ} (d : (dualGraph A small pt).Dart)
    (degree : (dualGraph A small pt).degree d.fst = n + 5)
    (pairs : Finset (Index n))
    (profile : ∀ i : Index n, (dualGraph A small pt).degree
      (EvenWheelIndependentHats.petal (original A small pt) (native A small pt) d i) =
        if i ∈ pairs ∨ i - 1 ∈ pairs then 5 else 6)
    (disjoint : ∀ i ∈ pairs, i + 1 ∉ pairs) (used : pairs.Nonempty) : False := by
  obtain ⟨admissible,bad,strict⟩ := Native.smaller (original A small pt) (native A small pt)
    d degree pairs profile disjoint used
  exact bad (small.minimal _ admissible (strict.trans_eq (dart_count A small pt)))

end
end FourColor.Augment.Local.Port.Wheel
