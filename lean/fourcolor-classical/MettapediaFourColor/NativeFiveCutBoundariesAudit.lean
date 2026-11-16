import MettapediaFourColor.NativeFiveCutBoundaries
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.ExactCutComponent.retainedDeleteComponentSide_connected,
    ``FourColor.ExactCutComponent.retainedDeleteComponentSide_crossingEdge,
    ``FourColor.ExactCutComponent.retainedDeleteComponentSide_crossingEdge_mem,
    ``FourColor.ExactCutComponent.not_crosses_distinct_retainedDeleteComponents,
    ``FourColor.MatchingFiveShoreBridge.deletion_component_cycle,
    ``FourColor.MatchingFiveShoreBridge.boundary_lower,
    ``FourColor.MatchingFiveShoreBridge.bridge_free,
    ``FourColor.NativeFiveCutBoundaries.matching,
    ``FourColor.NativeFiveCutBoundaries.boundaries,
    ``FourColor.NativeFiveCutBoundaries.port_budget,
    ``FourColor.NativeFiveCutBoundaries.bounded_boundaries]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.Bulk,
    `FourColor.Present, `FourColor.Configurations,
    `FourColor.theConfig, `FourColor.theRedpart, `FourColor.Discharge,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.TriangleChainComplete,
    `FourColor.P2Replay62, `FourColor.WheelComplete,
    `FourColor.DiamondProfileData, `FourColor.WheelRepairData,
    `FourColor.ExceptionalRepairData, `FourColor.check_reducible_valid,
    `FourColor.check_reducible_valid_num, `FourColor.check_reducible_valid_at,
    `FourColor.Hypermap.MinimalCounterExample, `FourColor.MinimalExceptionalEmbedding,
    `FourColor.ReferenceEvenWheelExclusion, `FourColor.ReferenceSixStarSupply,
    `FourColor.InducedFiveCycleFilling, `FourColor.InducedFiveCycleShore,
    `FourColor.InducedFiveCycleCrossings,
    (Name.str `Mettapedia.GraphTheory.FourColor.GoertzelV24TwoEdgeCutMinimality
      "GraphBackedVertexMinimalTaitCounterexample"),
    `Mettapedia.GraphTheory.FourColor.L0TwoFaceMinimumRepair,
    `Mettapedia.GraphTheory.FourColor.L0NativeTwoFaceRepair]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut all : NameSet := {}
  for root in roots do
    let mut todo := [root]
    let mut seen : NameSet := {}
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
    if root == ``FourColor.MatchingFiveShoreBridge.bridge_free then
      for old in [
        `Mettapedia.GraphTheory.FourColor.GoertzelV24FourEdgeCutRetainedBridge.retainedCutGraph_edgeBridgeFree,
        `Mettapedia.GraphTheory.FourColor.CyclicMinimumShoreBridge.shore_bridge_free] do
        if seen.toList.any (old.isPrefixOf ·) then
          throwError m!"Exact five-shore proof depends on an older small-cut bridge theorem: {old}"
    if root == ``FourColor.NativeFiveCutBoundaries.bounded_boundaries then
      for required in [``FourColor.NativeInducedFiveCut.crossing_matching,
        ``FourColor.MatchingFiveShoreBridge.deletion_component_cycle,
        ``FourColor.MatchingFiveShoreBridge.bridge_free,
        ``Mettapedia.GraphTheory.FourColor.L0NativeMinimumPerimeter.boundary_exists,
        ``FourColor.NativeFiveCutBoundaries.port_budget,
        ``FourColor.ExactCutFaceBudget.perimeter_budget] do
        unless seen.contains required do
          throwError m!"Missing actual boundary consumer dependency: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Original five-cut simple boundaries: {roots.length} roots; \
    {all.toList.length} declarations. Standard axioms only. Both actual simple \
    circuits are supplied with joint length at most twenty; universal ten-cycle \
    equality and hexagonal-ring classification remain open."
