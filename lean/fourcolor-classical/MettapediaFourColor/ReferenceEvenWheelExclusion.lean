import MettapediaFourColor.EvenWheelCarrierRepair
import MettapediaFourColor.ReferenceRotationMinimal

/-!
# The native wheel reduction in the actual reference induction domain

The reference counterexample supplies graph-backed native minimality.
The primal and facial-dual dart equivalences preserve the exact old dart
count. Its own smaller-map colouring principle therefore contradicts the
native wheel reduction, without a separate minimality assumption on a
relabelled map and without a configuration repair certificate.
-/

namespace FourColor.ReferenceEvenWheelExclusion

open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24RotationSystemPrimalGraphBacking GoertzelV24MinimalFaceIntersections
open ReferenceRotationRealization
open EvenWheelBoundaryReading (Index)

noncomputable section
attribute [local instance] Classical.propDecidable Classical.typeDecidableEq
set_option backward.isDefEq.respectTransparency false

attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) := Fintype.ofFinite _

variable {D : Type} [Fintype D] [DecidableEq D]
  (G : Hypermap D) (minimal : G.MinimalCounterExample) (point : D)

abbrev original := minimalGraphData G minimal point
abbrev native := minimal_graphbacked G minimal point
abbrev dualGraph := MinimalExceptionalEmbedding.graph
  (original G minimal point) (native G minimal point)

theorem dart_count : Nat.card (dualGraph G minimal point).Dart = Nat.card D := by
  let primal := primalDartEquiv (minimalRotation G minimal point)
    (minimal_simple G minimal point)
  let dual := ActualDualRotation.darts (original G minimal point).toRotationSystem
    (native G minimal point).facesTwoSided
    (pairwiseUniqueSharedInteriorEdges (original G minimal point) (native G minimal point))
  exact (Nat.card_congr (primal.trans dual)).symm

/-- A true reference minimal counterexample cannot contain the supplied
matched even-wheel profile. The occurrence geometry is its only local
input; smaller-map colourability comes from the actual reference field. -/
theorem exclude {n : ℕ} (d : (dualGraph G minimal point).Dart)
    (degree : (dualGraph G minimal point).degree d.fst = n + 5)
    (pairs : Finset (Index n))
    (profile : ∀ i : Index n, (dualGraph G minimal point).degree
      (EvenWheelIndependentHats.petal (original G minimal point) (native G minimal point) d i) =
        if i ∈ pairs ∨ i - 1 ∈ pairs then 5 else 6)
    (even : Even (n + 5)) (disjoint : ∀ i ∈ pairs, i + 1 ∉ pairs) : False := by
  obtain ⟨admissible, bad, strict⟩ := EvenWheelCarrierRepair.smaller_counterexample
    (original G minimal point) (native G minimal point) d degree pairs profile even disjoint
  apply bad
  apply minimal.minimal _ admissible
  exact strict.trans_eq (dart_count G minimal point)

end
end FourColor.ReferenceEvenWheelExclusion
