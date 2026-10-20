import MettapediaFourColor.EvenWheelNativeRepair
import MettapediaFourColor.EvenWheelHatConsumers

/-!
# Two actual-map consumers of uniform wheel reconstruction

The inputs are actual complete degree profiles at a native hub. Every
colouring of the displayed exact quotient reconstructs with its entire
exterior witness retained. Both consumers share the same reconstruction
and geometric supply arguments. No planar quotient is assumed colourable.
-/

namespace FourColor.EvenWheelNativeConsumers

open SimpleGraph
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24TwoEdgeCutMinimality
open MinimalExceptionalEmbedding (graph)
open EvenWheelIndependentHats (petal)
open EvenWheelNativeRepair (Exterior ReducedVertex quotient)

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

namespace Six

abbrev pairs := EvenWheelHatConsumers.Six.pairs

variable (d : (graph original minimal).Dart)
  (degree : (graph original minimal).degree d.fst = 6)
  (given : ∀ i : EvenWheelBoundaryReading.Index 1,
    (graph original minimal).degree (petal original minimal d i) = if i.val < 2 then 5 else 6)

abbrev profile := EvenWheelHatConsumers.Six.profile original minimal d given

abbrev source := EvenWheelNativeRepair.source original minimal d degree pairs
  (profile original minimal d given)

theorem reconstruct (C : (source original minimal d degree given).Coloring Color) :
    ∃ full : (graph original minimal).Coloring Color,
      (∀ v : Exterior original minimal d (n := 1), full v.val =
        C (quotient original minimal d degree pairs (profile original minimal d given) v.val)) ∧
      full d.fst = C none :=
  EvenWheelNativeRepair.reconstruct original minimal d degree pairs
    (profile original minimal d given) (by decide +kernel) (by decide +kernel) C

theorem strict_descent :
    Nat.card (ReducedVertex original minimal d degree pairs (profile original minimal d given)) <
      Nat.card (GoertzelV24FaceOrbitIncidence.OrbitFace original.toRotationSystem) :=
  EvenWheelNativeRepair.strict_descent original minimal d degree pairs
    (profile original minimal d given)

theorem contracted_connected : ((graph original minimal).induce
    {v | quotient original minimal d degree pairs
      (profile original minimal d given) v = none}).Connected :=
  EvenWheelNativeRepair.contracted_connected original minimal d degree pairs
    (profile original minimal d given)

end Six

namespace Eight

abbrev pairs := EvenWheelHatConsumers.Eight.pairs

variable (d : (graph original minimal).Dart)
  (degree : (graph original minimal).degree d.fst = 8)
  (given : ∀ i : EvenWheelBoundaryReading.Index 3,
    (graph original minimal).degree (petal original minimal d i) = 6)

abbrev profile := EvenWheelHatConsumers.Eight.profile original minimal d given

abbrev source := EvenWheelNativeRepair.source original minimal d degree pairs
  (profile original minimal d given)

theorem reconstruct (C : (source original minimal d degree given).Coloring Color) :
    ∃ full : (graph original minimal).Coloring Color,
      (∀ v : Exterior original minimal d (n := 3), full v.val =
        C (quotient original minimal d degree pairs (profile original minimal d given) v.val)) ∧
      full d.fst = C none :=
  EvenWheelNativeRepair.reconstruct original minimal d degree pairs
    (profile original minimal d given) (by decide +kernel) (by decide +kernel) C

theorem strict_descent :
    Nat.card (ReducedVertex original minimal d degree pairs (profile original minimal d given)) <
      Nat.card (GoertzelV24FaceOrbitIncidence.OrbitFace original.toRotationSystem) :=
  EvenWheelNativeRepair.strict_descent original minimal d degree pairs
    (profile original minimal d given)

theorem contracted_connected : ((graph original minimal).induce
    {v | quotient original minimal d degree pairs
      (profile original minimal d given) v = none}).Connected :=
  EvenWheelNativeRepair.contracted_connected original minimal d degree pairs
    (profile original minimal d given)

end Eight

end
end FourColor.EvenWheelNativeConsumers
