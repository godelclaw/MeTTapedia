import MettapediaFourColor.HexFanCapacityMixedRepair
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.FanRepairCapacity.demand_le_supply,
    ``FourColor.FanRepairCapacity.clique_packing,
    ``FourColor.FanRepairCapacity.native_demand,
    ``FourColor.FanRepairCapacity.native_obstruction,
    ``FourColor.HexFanCapacityGeometry.native_geometry,
    ``FourColor.HexFanCapacityGeometry.degrees,
    ``FourColor.HexFanCapacityGeometry.twelve,
    ``FourColor.HexFanCapacityGeometry.blocks_clique,
    ``FourColor.HexFanCapacityGeometry.twice,
    ``FourColor.HexFanCapacityGeometry.one_defect_per_fan,
    ``FourColor.HexFanCapacityObstruction.at_least_twelve,
    ``FourColor.HexFanCapacityObstruction.at_most_ten,
    ``FourColor.HexFanCapacityObstruction.no_hexagonal_cancellation,
    ``FourColor.HexFanCapacityMixedRepair.independent,
    ``FourColor.HexFanCapacityMixedRepair.cancel,
    ``FourColor.HexFanCapacityMixedRepair.complete_reconstruction]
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
  logInfo m!"Native fan capacity obstruction and mixed reconstruction: \
    {roots.length} roots; {all.toList.length} declarations."
