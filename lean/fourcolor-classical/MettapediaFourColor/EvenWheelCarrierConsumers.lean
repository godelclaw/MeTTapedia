import MettapediaFourColor.EvenWheelCarrierConnected
import MettapediaFourColor.EvenWheelCarrierRepair

/-!
# Two native consumers of connected retained-dart geometry

The degree-six wheel with one adjacent pentagon pair and the degree-eight
all-hexagon wheel have connected carriers and realize every quotient
label. Both use the same complete-star and exterior-path proofs.
-/

namespace FourColor.EvenWheelCarrierConsumers

open SimpleGraph
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24TwoEdgeCutMinimality
open MinimalExceptionalEmbedding (graph)
open EvenWheelIndependentHats (petal)
open EvenWheelHatConsumers

noncomputable section
set_option backward.isDefEq.respectTransparency false

attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) := Fintype.ofFinite _

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (original : Data G) (minimal : GraphBackedVertexMinimalTaitCounterexample original)

theorem six (d : (graph original minimal).Dart)
    (degree : (graph original minimal).degree d.fst = 6)
    (given : ∀ i : EvenWheelBoundaryReading.Index 1,
      (graph original minimal).degree (petal original minimal d i) =
        if i.val < 2 then 5 else 6) :
    (EvenWheelDartCarrier.carrier original minimal d degree Six.pairs
      (Six.profile original minimal d given)).Connected ∧
    Function.Surjective (fun e : EvenWheelCarrierConnected.Dart original minimal d degree
      Six.pairs (Six.profile original minimal d given) =>
        EvenWheelNativeRepair.quotient original minimal d degree Six.pairs
          (Six.profile original minimal d given) e.val.fst) :=
  ⟨EvenWheelCarrierConnected.connected original minimal d degree Six.pairs
      (Six.profile original minimal d given) (by decide +kernel),
    EvenWheelCarrierConnected.label_surjective original minimal d degree Six.pairs
      (Six.profile original minimal d given)⟩

theorem eight (d : (graph original minimal).Dart)
    (degree : (graph original minimal).degree d.fst = 8)
    (given : ∀ i : EvenWheelBoundaryReading.Index 3,
      (graph original minimal).degree (petal original minimal d i) = 6) :
    (EvenWheelDartCarrier.carrier original minimal d degree Eight.pairs
      (Eight.profile original minimal d given)).Connected ∧
    Function.Surjective (fun e : EvenWheelCarrierConnected.Dart original minimal d degree
      Eight.pairs (Eight.profile original minimal d given) =>
        EvenWheelNativeRepair.quotient original minimal d degree Eight.pairs
          (Eight.profile original minimal d given) e.val.fst) :=
  ⟨EvenWheelCarrierConnected.connected original minimal d degree Eight.pairs
      (Eight.profile original minimal d given) (by decide +kernel),
    EvenWheelCarrierConnected.label_surjective original minimal d degree Eight.pairs
      (Eight.profile original minimal d given)⟩

theorem six_reduction (d : (graph original minimal).Dart)
    (degree : (graph original minimal).degree d.fst = 6)
    (given : ∀ i : EvenWheelBoundaryReading.Index 1,
      (graph original minimal).degree (petal original minimal d i) =
        if i.val < 2 then 5 else 6) :
    Hypermap.PlanarBridgelessPlainPrecubic
      (EvenWheelDartCarrier.carrier original minimal d degree Six.pairs
        (Six.profile original minimal d given)).dual ∧
    ¬ (EvenWheelDartCarrier.carrier original minimal d degree Six.pairs
      (Six.profile original minimal d given)).dual.FourColorable ∧
    Nat.card (EvenWheelCarrierConnected.Dart original minimal d degree Six.pairs
      (Six.profile original minimal d given)) < Nat.card (graph original minimal).Dart :=
  EvenWheelCarrierRepair.smaller_counterexample original minimal d degree Six.pairs
    (Six.profile original minimal d given) (by decide +kernel) (by decide +kernel)

theorem eight_reduction (d : (graph original minimal).Dart)
    (degree : (graph original minimal).degree d.fst = 8)
    (given : ∀ i : EvenWheelBoundaryReading.Index 3,
      (graph original minimal).degree (petal original minimal d i) = 6) :
    Hypermap.PlanarBridgelessPlainPrecubic
      (EvenWheelDartCarrier.carrier original minimal d degree Eight.pairs
        (Eight.profile original minimal d given)).dual ∧
    ¬ (EvenWheelDartCarrier.carrier original minimal d degree Eight.pairs
      (Eight.profile original minimal d given)).dual.FourColorable ∧
    Nat.card (EvenWheelCarrierConnected.Dart original minimal d degree Eight.pairs
      (Eight.profile original minimal d given)) < Nat.card (graph original minimal).Dart :=
  EvenWheelCarrierRepair.smaller_counterexample original minimal d degree Eight.pairs
    (Eight.profile original minimal d given) (by decide +kernel) (by decide +kernel)

end
end FourColor.EvenWheelCarrierConsumers
