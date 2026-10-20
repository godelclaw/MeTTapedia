import MettapediaFourColor.EvenWheelIndependentHats

/-!
# Two native consumers of independent-hat supply

The six-wheel has one adjacent pentagon pair and four hexagonal petals.
The eight-wheel has eight hexagonal petals. Both derive independence of
their actual contracted hats from the same unbounded geometric theorem.
No exterior graph or colouring is selected to make the guard hold.
-/

namespace FourColor.EvenWheelHatConsumers

open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24TwoEdgeCutMinimality
open MinimalExceptionalEmbedding (graph rotation)
open EvenWheelIndependentHats (petal retained)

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

def pairs : Finset (EvenWheelBoundaryReading.Index 1) := {0}

private theorem word : ∀ i : EvenWheelBoundaryReading.Index 1,
    (i ∈ pairs ∨ i - 1 ∈ pairs) ↔ i.val < 2 := by decide +kernel

theorem profile (d : (graph original minimal).Dart)
    (given : ∀ i : EvenWheelBoundaryReading.Index 1,
      (graph original minimal).degree (petal original minimal d i) =
        if i.val < 2 then 5 else 6) :
    ∀ i : EvenWheelBoundaryReading.Index 1,
      (graph original minimal).degree (petal original minimal d i) =
        if i ∈ pairs ∨ i - 1 ∈ pairs then 5 else 6 := by
  intro i
  simpa only [word] using given i

/-- The actual R019 degree profile supplies the nonedge guard for its
five contracted hats at every native occurrence. -/
theorem independent (d : (graph original minimal).Dart)
    (degree : (graph original minimal).degree d.fst = 6)
    (given : ∀ i : EvenWheelBoundaryReading.Index 1,
      (graph original minimal).degree (petal original minimal d i) =
        if i.val < 2 then 5 else 6) :
    ∀ u ∈ retained original minimal d degree pairs (profile original minimal d given),
    ∀ v ∈ retained original minimal d degree pairs (profile original minimal d given),
      ¬ (graph original minimal).Adj u v :=
  EvenWheelIndependentHats.retained_independent original minimal d degree pairs
    (profile original minimal d given)

end Six

namespace Eight

def pairs : Finset (EvenWheelBoundaryReading.Index 3) := ∅

theorem profile (d : (graph original minimal).Dart)
    (given : ∀ i : EvenWheelBoundaryReading.Index 3,
      (graph original minimal).degree (petal original minimal d i) = 6) :
    ∀ i : EvenWheelBoundaryReading.Index 3,
      (graph original minimal).degree (petal original minimal d i) =
        if i ∈ pairs ∨ i - 1 ∈ pairs then 5 else 6 := by
  intro i
  simpa only [pairs, Finset.notMem_empty, or_self, ite_false] using given i

/-- A distinct degree-eight consumer, with eight contracted hats and
unrestricted exterior size. -/
theorem independent (d : (graph original minimal).Dart)
    (degree : (graph original minimal).degree d.fst = 8)
    (given : ∀ i : EvenWheelBoundaryReading.Index 3,
      (graph original minimal).degree (petal original minimal d i) = 6) :
    ∀ u ∈ retained original minimal d degree pairs (profile original minimal d given),
    ∀ v ∈ retained original minimal d degree pairs (profile original minimal d given),
      ¬ (graph original minimal).Adj u v :=
  EvenWheelIndependentHats.retained_independent original minimal d degree pairs
    (profile original minimal d given)

end Eight

end
end FourColor.EvenWheelHatConsumers
