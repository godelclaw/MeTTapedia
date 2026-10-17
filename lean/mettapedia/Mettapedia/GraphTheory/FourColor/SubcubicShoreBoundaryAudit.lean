import Mettapedia.GraphTheory.FourColor.SubcubicShoreBoundary
import Mettapedia.GraphTheory.FourColor.L0NativeCyclicShoreAudit
import Lean.Util.CollectAxioms

/-! Audit simple facial cycles on actual connected bridge-free edge shores.
The original cubic APIs reuse the degree-at-most-three proofs. The audit
checks exact dart and edge support, Euler supply and backward compatibility.
Native minimum-to-shore transport and inward peeling remain separate. -/

open Lean Elab Command
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let roots : List (Name × List Name) := [
    (``scalarSupportGraph_isCycles_of_degree_le_three,[]),
    (``exists_rootedFaceCycle_of_degree_le_three,[``scalarSupportGraph_isCycles_of_degree_le_three]),
    (``GoertzelV24BridgelessFaceTwoSided.orbitFacesTwoSided_of_euler_edgeBridgeFree,[]),
    (``SubcubicShoreBoundary.endpoints_injective,[]),
    (``SubcubicShoreBoundary.two_sided,[``GoertzelV24BridgelessFaceTwoSided.orbitFacesTwoSided_of_euler_edgeBridgeFree,``EdgeShoreRotation.euler]),
    (``SubcubicShoreBoundary.rooted_cycle,[``exists_rootedFaceCycle_of_degree_le_three,``SubcubicShoreBoundary.two_sided,``SubcubicShoreBoundary.endpoints_injective,``RotationSystemExactTransport.twoSided]),
    (``exists_rootedFaceCycle,[``exists_rootedFaceCycle_of_degree_le_three]),
    (``GoertzelV24BridgelessFaceTwoSided.orbitFacesTwoSided_of_edgeBridgeFree,[``GoertzelV24BridgelessFaceTwoSided.orbitFacesTwoSided_of_euler_edgeBridgeFree])]
  let allowed : List Name := [``propext,``Classical.choice,``Quot.sound]
  let forbidden : List Name := [
    `Mettapedia.GraphTheory.FourColor.GoertzelV24TwoEdgeCutMinimality.GraphBackedVertexMinimalTaitCounterexample,
    `sorryAx,
    `Lean.ofReduceBool,
    `FourColor,
    `MettapediaFourColor,
    `Mettapedia.GraphTheory.Basic,
    `Mettapedia.GraphTheory.FourColor.SourceReconstructionClassical,
    `Mettapedia.GraphTheory.FourColor.WheelRepairData,
    `Mettapedia.GraphTheory.FourColor.ExceptionalRepairData,
    `Mettapedia.GraphTheory.FourColor.L0SignedCountObstruction]
  let mut all : NameSet := {}
  for (root,required) in roots do
    let mut seen : NameSet := {}
    let mut todo := [root]
    while !todo.isEmpty do
      let name := todo.head!
      todo := todo.tail!
      if !seen.contains name then
        seen := seen.insert name
        all := all.insert name
        if forbidden.any (·.isPrefixOf name) then
          throwError m!"Forbidden dependency in {root}: {name}"
        if let some info := env.find? name then
          todo := info.getUsedConstantsAsSet.toList ++ todo
    for name in required do
      unless seen.contains name do
        throwError m!"Missing load-bearing dependency in {root}: {name}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
  logInfo m!"Subcubic shore boundary: {roots.length} roots; \
    {all.toList.length} declarations; standard axioms only. Binary-flow \
    parity and Euler give simple facial cycles in the actual connected \
    bridge-free first-return shore, retaining ordered darts and exact \
    edge support. Cubic APIs consume the same general proofs. The native \
    minimum-to-shore transport, inward cut and unrestricted L0 selection \
    remain open. No complete Four Colour theorem, noncolourable minimality \
    or large legacy tables supply the result."
