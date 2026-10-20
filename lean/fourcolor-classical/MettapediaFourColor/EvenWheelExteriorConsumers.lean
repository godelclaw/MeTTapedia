import MettapediaFourColor.EvenWheelExteriorConnected

/-!
# Two native consumers of exterior connectedness

The adjacent-pentagon six-wheel and the all-hexagon eight-wheel use the
same complete-star path argument. The exterior is the whole complement
of the actual collapsed fibre, with every ambient edge retained.
-/

namespace FourColor.EvenWheelExteriorConsumers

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

theorem six_connected (d : (graph original minimal).Dart)
    (degree : (graph original minimal).degree d.fst = 6)
    (given : ∀ i : EvenWheelBoundaryReading.Index 1,
      (graph original minimal).degree (petal original minimal d i) =
        if i.val < 2 then 5 else 6) :
    ((graph original minimal).induce
      (EvenWheelHatPaths.outside original minimal d degree Six.pairs
        (Six.profile original minimal d given))).Connected :=
  EvenWheelExteriorConnected.connected original minimal d degree Six.pairs
    (Six.profile original minimal d given) (by decide +kernel)

theorem eight_connected (d : (graph original minimal).Dart)
    (degree : (graph original minimal).degree d.fst = 8)
    (given : ∀ i : EvenWheelBoundaryReading.Index 3,
      (graph original minimal).degree (petal original minimal d i) = 6) :
    ((graph original minimal).induce
      (EvenWheelHatPaths.outside original minimal d degree Eight.pairs
        (Eight.profile original minimal d given))).Connected :=
  EvenWheelExteriorConnected.connected original minimal d degree Eight.pairs
    (Eight.profile original minimal d given) (by decide +kernel)

end
end FourColor.EvenWheelExteriorConsumers
