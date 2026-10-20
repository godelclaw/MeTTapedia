import MettapediaFourColor.EvenWheelCarrierPlanar
import MettapediaFourColor.QuotientDartColoring

/-!
# Native wheel reduction with the complete colouring witness retained

Every graph colouring of the smaller carrier descends through its exact
vertex labels and reconstructs the original graph. One quotient colouring
is shared by all exterior ports, hats and petal repairs. The smaller map's
planarity, precubic dual and strict dart descent are supplied by the same
native geometry.
-/

namespace FourColor.EvenWheelCarrierRepair

open SimpleGraph
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24TwoEdgeCutMinimality GoertzelV24FaceOrbitIncidence
open MinimalExceptionalEmbedding (graph)
open EvenWheelNativeRepair (quotient ReducedVertex Exterior)
open EvenWheelBoundaryReading (Index)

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
  {n : ℕ} (d : (graph original minimal).Dart)
  (degree : (graph original minimal).degree d.fst = n + 5)
  (pairs : Finset (Index n))
  (profile : ∀ i : Index n, (graph original minimal).degree
    (EvenWheelIndependentHats.petal original minimal d i) =
      if i ∈ pairs ∨ i - 1 ∈ pairs then 5 else 6)

local instance : Fintype (OrbitFace original.toRotationSystem) := Fintype.ofFinite _

/-- The complete supplied colouring is transported and reconstructed.
All interface agreements refer to the same actual quotient witness. -/
theorem reconstruct (even : Even (n + 5)) (disjoint : ∀ i ∈ pairs, i + 1 ∉ pairs)
    (k : EvenWheelCarrierConnected.Dart original minimal d degree pairs profile → Color)
    (proper :
      (EvenWheelDartCarrier.carrier original minimal d degree pairs profile).GraphColoring k) :
    ∃ C : (EvenWheelNativeRepair.source original minimal d degree pairs profile).Coloring Color,
      ∃ full : (graph original minimal).Coloring Color,
        (∀ e : EvenWheelCarrierConnected.Dart original minimal d degree pairs profile,
          C (quotient original minimal d degree pairs profile e.val.fst) = k e) ∧
        (∀ v : Exterior original minimal d (n := n),
          full v.val = C (quotient original minimal d degree pairs profile v.val)) ∧
        full d.fst = C none := by
  have exact_nodes := (EvenWheelCarrierPlanar.planar_and_faithful
    original minimal d degree pairs profile disjoint).2
  let C' := QuotientDartColoring.coloring (MinimalExceptionalEmbedding.rotation original minimal)
    (MinimalExceptionalEmbedding.triangular original minimal)
    (quotient original minimal d degree pairs profile)
    (EvenWheelCarrierConnected.label_surjective original minimal d degree pairs profile)
    (fun a b same => (exact_nodes a b).mpr same) k proper
  have source_eq := EvenWheelNativeRepair.source_eq original minimal d degree pairs profile
  let C : (EvenWheelNativeRepair.source original minimal d degree pairs profile).Coloring Color :=
    SimpleGraph.Coloring.mk C' (by
      intro a b edge
      exact C'.valid (source_eq ▸ edge))
  obtain ⟨full, agrees, hub⟩ := EvenWheelNativeRepair.reconstruct
    original minimal d degree pairs profile even disjoint C
  refine ⟨C, full, ?_, agrees, hub⟩
  intro e
  change C' (quotient original minimal d degree pairs profile e.val.fst) = k e
  exact QuotientDartColoring.coloring_dart _ _ _ _ _ _ _ e

/-- All smaller-map admissibility fields required by dart induction are
supplied; strict descent is on actual darts. -/
theorem smaller_admissible (disjoint : ∀ i ∈ pairs, i + 1 ∉ pairs) :
    Hypermap.PlanarBridgelessPlainPrecubic
      (EvenWheelDartCarrier.carrier original minimal d degree pairs profile).dual ∧
      Nat.card (EvenWheelCarrierConnected.Dart original minimal d degree pairs profile) <
        Nat.card (graph original minimal).Dart := by
  have local_geo := EvenWheelDartCarrier.local_geometry original minimal d degree pairs profile
  have planar := (EvenWheelCarrierPlanar.planar_and_faithful
    original minimal d degree pairs profile disjoint).1
  refine ⟨⟨⟨⟨(Hypermap.planar_dual _).mpr planar,
    (Hypermap.bridgeless_dual _).mpr local_geo.2.1⟩,
      (Hypermap.plain_dual _).mpr local_geo.1⟩, local_geo.2.2⟩,
    EvenWheelDartCarrier.strict_darts original minimal d degree pairs profile⟩

/-- A colouring of the smaller dual would reconstruct a forbidden
colouring of the original actual dual. -/
theorem not_colorable (even : Even (n + 5))
    (disjoint : ∀ i ∈ pairs, i + 1 ∉ pairs) :
    ¬ Hypermap.FourColorable
      (EvenWheelDartCarrier.carrier original minimal d degree pairs profile).dual := by
  rintro ⟨k, proper⟩
  have graph_colour := (Hypermap.coloring_dual_iff k).mp proper
  obtain ⟨C, full, _⟩ := reconstruct original minimal d degree pairs profile
    even disjoint k graph_colour
  apply ActualDualContract.not_colorable original minimal
  refine ⟨fun e => full e.fst, ?_, ?_⟩
  · intro e same
    exact full.valid e.adj same.symm
  · intro e
    exact congrArg full
      ((MinimalExceptionalEmbedding.rotation original minimal).vertexRotation_fst e)

/-- A matched even wheel carries an admissible strictly smaller
counterexample. This is the standard descent consumer of the full joint
reconstruction law, with all geometry supplied natively. -/
theorem smaller_counterexample (even : Even (n + 5))
    (disjoint : ∀ i ∈ pairs, i + 1 ∉ pairs) :
    Hypermap.PlanarBridgelessPlainPrecubic
      (EvenWheelDartCarrier.carrier original minimal d degree pairs profile).dual ∧
    ¬ Hypermap.FourColorable
      (EvenWheelDartCarrier.carrier original minimal d degree pairs profile).dual ∧
    Nat.card (EvenWheelCarrierConnected.Dart original minimal d degree pairs profile) <
      Nat.card (graph original minimal).Dart := by
  have geometry := smaller_admissible original minimal d degree pairs profile disjoint
  exact ⟨geometry.1,
    not_colorable original minimal d degree pairs profile even disjoint, geometry.2⟩

include d degree profile in
open scoped Classical in
/-- In the classical dart-minimal domain, the actual smaller admissible
map contradicts minimality. The classical occurrence bridge must supply
that domain; no complete colouring theorem is used. -/
theorem exclude_of_reference_minimal
    (reference : (DualGraphQuery.map
      (MinimalExceptionalEmbedding.rotation original minimal)).MinimalCounterExample)
    (even : Even (n + 5)) (disjoint : ∀ i ∈ pairs, i + 1 ∉ pairs) : False := by
  classical
  let : Fintype (OrbitFace original.toRotationSystem) := Fintype.ofFinite _
  obtain ⟨geometry, bad, strict⟩ :=
    smaller_counterexample original minimal d degree pairs profile even disjoint
  exact bad (reference.minimal _ geometry strict)

end
end FourColor.EvenWheelCarrierRepair
