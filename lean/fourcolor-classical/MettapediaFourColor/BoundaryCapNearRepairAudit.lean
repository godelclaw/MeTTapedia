import MettapediaFourColor.BoundaryCapNearRepair
import Lean.Util.CollectAxioms

open Lean Elab Command FourColor

run_cmd do
  let env ← getEnv
  let roots := [``KempeFourExpansion.prepare, ``KempeFourExpansion.repairs,
    ``BoundaryCapNearRepair.trace_exact, ``BoundaryCapNearRepair.repair_auxiliary,
    ``BoundaryCapNearRepair.target_edge, ``BoundaryCapNearRepair.valid_away,
    ``BoundaryCapNearRepair.finish, ``BoundaryCapNearRepair.finish_trace,
    ``BoundaryCapNearRepair.compatible_near_repair]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.Bulk,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.reducible_all,
    `FourColor.reducibility, `FourColor.DiamondProfileData,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData]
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
    let required := if root == ``BoundaryCapNearRepair.compatible_near_repair then
        [``BoundaryCapNearRepair.trace_exact, ``KempeFourExpansion.repairs,
          ``KempeFourFan.prepare, ``KempeFourFan.closed,
          ``BoundaryCapNearRepair.target_edge]
      else []
    for needed in required do
      unless seen.contains needed do
        throwError m!"Missing joint near-repair dependency in {root}: {needed}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Joint cap near-repair: {roots.length} roots."
  logInfo m!"Dependency closure: {all.toList.length} declarations."
