import MettapediaFourColor.ConservedGraphFlow
import Mettapedia.GraphTheory.FourColor.GoertzelV24MinimalPairDeletion
import Mettapedia.GraphTheory.FourColor.GoertzelV24AdjacentPairAmbientOneZeroFlow

/-!
# An exact one-zero flow on a specified edge

Colour the smaller cap obtained by deleting the selected adjacent pair.
The colouring lifts to an edge field of the original rotation system,
with conservation at every vertex and the selected edge as its only zero.
-/

namespace FourColor.MinimalSingletonContract

open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24TwoEdgeCutMinimality GoertzelV24MinimalTriangleFree
open GoertzelV24SimpleGraphTaitBridge GoertzelV24RotationVertexCutProfile
open GoertzelV24AdjacentPairBoundary GoertzelV24AdjacentPairInsertion
open GoertzelV24AdjacentPairInsertion.AdjacentPairData
open RotationConservedFacePotential
open scoped BigOperators

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (original : Data G)

variable (minimal : GraphBackedVertexMinimalTaitCounterexample original)
include minimal

/-- A smaller planar cap supplies a conserved field with the selected edge
as its exact zero set. Every other original edge remains nonzero. -/
theorem one_zero (d : G.Dart) :
    ∃ field : G.edgeSet → Mettapedia.GraphTheory.FourColor.Color,
      Conserved original.toRotationSystem field ∧
      ∀ e, field e = 0 ↔ e = original.toRotationSystem.edgeOf d := by
  obtain ⟨data, first, second, _, C, hC, _⟩ :=
    exists_cyclicallyOrdered_deletedColoring_of_vertexMinimalTaitCounterexample
      original minimal d.adj
  have cubic := incidentEdgeFinset_card_eq_three_of_toRotationSystem_isCubic
    original minimal.spherical.cubic
  have noColour := graphBackedVertexMinimalTaitCounterexample_not_graphTaitColorable
    original minimal
  let field := oneZeroAmbientChain data C
  have flow : IsGraphFlow G field :=
    (oneZeroAmbientChain_isCDLGoodFlow_of_not_taitColorable data cubic noColour C hC).1
  have central : centralEdge data = original.toRotationSystem.edgeOf d := by
    apply Subtype.ext
    change s(data.firstVertex, data.secondVertex) = d.edge
    rw [first, second]
    rfl
  refine ⟨field, conserved_of_graph_flow original field flow, ?_⟩
  intro e
  exact (oneZeroAmbientChain_eq_zero_iff data cubic C hC e).trans (by rw [central])

end
end FourColor.MinimalSingletonContract
