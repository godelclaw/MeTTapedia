import Mettapedia.GraphTheory.FourColor.GoertzelV24MinimalPairDeletion
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mettapedia.GraphTheory.FourColor.GoertzelV24AdjacentPairAmbientClosureCrossFacePairDifferenceBoundaryFaceFusionChainRebaseFaceCircuitRecoveryTransferPrimalCutAttachment
import Mettapedia.GraphTheory.FourColor.GoertzelV24FourEdgeCutGluing
import Mettapedia.GraphTheory.FourColor.GoertzelV24RecoveredAdjacentPairFusionChainNormalForm
import Mettapedia.GraphTheory.FourColor.GoertzelV24RotationVertexCutProfile
import Mettapedia.GraphTheory.FourColor.GoertzelV24SimpleGraphTaitBridge

namespace Mettapedia.GraphTheory.FourColor

namespace GoertzelV24MinimalTriangleFree

open GoertzelV24AdjacentPairBoundary
open GoertzelV24AdjacentPairBoundary.AdjacentPairData
open GoertzelV24CubicSmallBoundaryCycle
open GoertzelV24FaceDualConnectedness
open GoertzelV24FourEdgeCutGluing
open GoertzelV24RecoveredAdjacentPairData
open GoertzelV24RecoveredAdjacentPairFusionChainNormalForm
open GoertzelV24RotationVertexCutProfile
open GoertzelV24SimpleGraphTaitBridge
open GoertzelV24TwoEdgeCutMinimality
open SimpleGraph
open SimpleGraphDartRotation

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [decidableAdjacency : DecidableRel G.Adj]

noncomputable section

attribute [local instance] minimalTriangleEdgeSetDecidableEq minimalTriangleLocallyFinite

/-- Every adjacent pair in cyclic five-edge-connected minimal normal form
therefore carries the complete finite cyclic Kempe profile used by the
fusion-chain transfer system. -/
theorem exists_cyclicKempeTransferProfile_of_cyclicallyFive
    (graphData : Data G)
    (minimal : GraphBackedVertexMinimalTaitCounterexample graphData)
    (hcyclic : CyclicallyFiveEdgeConnected G)
    {first second : V} (hadj : G.Adj first second) :
    HasCyclicKempeTransferProfile graphData first second := by
  exact (exists_cyclicallyOrdered_deletedColoring_of_cyclicallyFive
    graphData minimal hcyclic hadj).hasCyclicKempeTransferProfile
      graphData minimal

/-- Every adjacent pair of a graph-backed vertex-minimal Tait
counterexample carries the finite cyclic Kempe transfer profile. -/
theorem exists_cyclicKempeTransferProfile_of_vertexMinimalTaitCounterexample
    (graphData : Data G)
    (minimal : GraphBackedVertexMinimalTaitCounterexample graphData)
    {first second : V} (hadj : G.Adj first second) :
    HasCyclicKempeTransferProfile graphData first second := by
  exact
    (exists_cyclicallyOrdered_deletedColoring_of_vertexMinimalTaitCounterexample
      graphData minimal hadj).hasCyclicKempeTransferProfile
        graphData minimal

/-- Every adjacent pair in cyclic five-edge-connected minimal normal form
therefore reaches the complete rotation-ordered fusion-chain resolution:
a strict primal circuit, disjoint fusion supports, or the certified
single-cross rebase-pumping residual. -/
theorem exists_rotationOrderedCyclicKempeFusionChainNormalForm_of_cyclicallyFive
    (graphData : Data G)
    (minimal : GraphBackedVertexMinimalTaitCounterexample graphData)
    (hcyclic : CyclicallyFiveEdgeConnected G)
    {first second : V} (hadj : G.Adj first second) :
    HasRotationOrderedCyclicKempeFusionChainNormalForm
      graphData minimal first second := by
  exact hasRotationOrderedFusionChainNormalForm_of_cyclicKempeTransferProfile
    graphData minimal
      (exists_cyclicKempeTransferProfile_of_cyclicallyFive
        graphData minimal hcyclic hadj)

/-- Every adjacent pair of a graph-backed vertex-minimal Tait
counterexample reaches the complete rotation-ordered fusion-chain normal
form without an additional connectivity premise. -/
theorem exists_rotationOrderedCyclicKempeFusionChainNormalForm_of_vertexMinimalTaitCounterexample
    (graphData : Data G)
    (minimal : GraphBackedVertexMinimalTaitCounterexample graphData)
    {first second : V} (hadj : G.Adj first second) :
    HasRotationOrderedCyclicKempeFusionChainNormalForm
      graphData minimal first second := by
  exact hasRotationOrderedFusionChainNormalForm_of_cyclicKempeTransferProfile
    graphData minimal
      (exists_cyclicKempeTransferProfile_of_vertexMinimalTaitCounterexample
        graphData minimal hadj)

/-- Every adjacent pair of a vertex-minimal counterexample reaches either a
structural fusion terminal or the certified finite exact-state rebase
dynamics.  This entry uses no restriction on face sizes. -/
theorem exists_rotationOrderedFusionTerminalOrRebasePumping_of_vertexMinimalTaitCounterexample
    (graphData : Data G)
    (minimal : GraphBackedVertexMinimalTaitCounterexample graphData)
    {first second : V} (hadj : G.Adj first second) :
    HasRotationOrderedFusionTerminalOrRebasePumping
      graphData minimal first second := by
  exact hasRotationOrderedFusionTerminalOrRebasePumping_of_normalForm
    graphData minimal
      (exists_rotationOrderedCyclicKempeFusionChainNormalForm_of_vertexMinimalTaitCounterexample
        graphData minimal hadj)

end

end GoertzelV24MinimalTriangleFree

end Mettapedia.GraphTheory.FourColor
