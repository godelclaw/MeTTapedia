import MettapediaFourColor.DefectCoreGeometry
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.MinimumRegionCore.delete_connected,
    ``FourColor.MinimumRegionCore.no_bypass,
    ``FourColor.MinimumRegionCore.outside_edges,
    ``FourColor.MinimumRegionCore.regular,
    ``FourColor.MinimumRegionCore.core_card,
    ``FourColor.MinimumRegionCore.outside_acyclic,
    ``FourColor.MinimumRegionGeometry.terminals_card,
    ``FourColor.MinimumRegionGeometry.cuts,
    ``FourColor.MinimumRegionGeometry.regular,
    ``FourColor.MinimumRegionGeometry.core_card,
    ``FourColor.MinimumRegionGeometry.core_contains,
    ``FourColor.MinimumRegionGeometry.outside_edges,
    ``FourColor.MinimumRegionGeometry.outside_degree,
    ``FourColor.MinimumRegionGeometry.outside_acyclic,
    ``FourColor.DefectCoreGeometry.supplied]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.Bulk,
    `FourColor.Present, `FourColor.Configurations,
    `FourColor.theConfig, `FourColor.theRedpart, `FourColor.Discharge,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.TriangleChainComplete,
    `FourColor.P2Replay62, `FourColor.WheelComplete,
    `FourColor.DiamondProfileData, `FourColor.WheelRepairData,
    `FourColor.ExceptionalRepairData, `FourColor.check_reducible_valid,
    `FourColor.check_reducible_valid_num, `FourColor.check_reducible_valid_at,
    `FourColor.Hypermap.MinimalCounterExample,
    `FourColor.MinimalExceptionalEmbedding]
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
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Minimum terminal regions and bounded exceptional cores: \
    {roots.length} roots; {all.toList.length} declarations."
