import MettapediaFourColor.ExactFiveTerminalPeeling
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.ExactFiveMatching.toggled_mem,
    ``FourColor.ExactFiveMatching.toggled_lt,
    ``FourColor.ExactFiveMatching.endpoint_unique,
    ``FourColor.ExactFiveMatching.matching,
    ``FourColor.NativeFiveCutBoundaries.boundaries_of_matching,
    ``FourColor.NativeFiveCutBoundaries.bounded_boundaries_of_matching,
    ``FourColor.NativeFiveShorePatch.port_unique_of_matching,
    ``FourColor.NativeFiveShorePatch.patch_geometry_of_unique,
    ``FourColor.NativeFiveCutLength.interior_cycle_of_unique,
    ``FourColor.NativeFiveCutLength.boundary_lower_ten_of_unique,
    ``FourColor.ExactFivePeeling.matching,
    ``FourColor.ExactFivePeeling.port_unique,
    ``FourColor.ExactFivePeeling.shore_lower,
    ``FourColor.ExactFivePeeling.ten_geometry,
    ``FourColor.ExactFivePeeling.interior_count,
    ``FourColor.ExactFivePeeling.inward,
    ``FourColor.ExactFiveTerminalPeeling.Chain.mono,
    ``FourColor.ExactFiveTerminalPeeling.reaches_five,
    ``FourColor.ExactFiveTerminalPeeling.reaches_original_star,
    ``FourColor.ExactFiveTerminalPeeling.unfilled_source]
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
    if root == ``FourColor.ExactFiveTerminalPeeling.unfilled_source then
      for required in [``FourColor.ExactFiveMatching.matching,
        ``FourColor.NativeFiveCutBoundaries.boundaries_of_matching,
        ``FourColor.NativeFiveShorePatch.patch_geometry_of_unique,
        ``FourColor.NativeFiveCutLength.interior_cycle_of_unique,
        ``FourColor.ExactFivePeeling.inward,
        ``FourColor.ExactFivePeeling.interior_count,
        ``FourColor.ExactFiveTerminalPeeling.reaches_five,
        ``FourColor.NativeFiveShoreFilling.five_shore_vertex] do
        unless seen.contains required do
          throwError m!"Missing actual peeling consumer dependency: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Actual five-cut terminal peeling: {roots.length} roots; \
    {all.toList.length} declarations. Standard axioms only. The source supplies \
    exact five-cuts losing ten actual vertices per step and a terminal original \
    degree-five star. Ordered layer and cylinder reconstruction remain open."
