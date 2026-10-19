import MettapediaFourColor.TriangleStripTransportObstruction
import Lean.Util.CollectAxioms

open Lean Elab Command FourColor.TriangleStripTransportObstruction

run_cmd do
  let env ← getEnv
  let roots := [``constructed_trace, ``target_trace_impossible, ``transfer_refuted,
    ``target_colourable, ``repaired_boundary]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.Bulk,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.DiamondProfileData,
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
    if root == ``transfer_refuted then
      for needed in [``constructed_trace, ``target_trace_impossible] do
        unless seen.contains needed do
          throwError m!"Missing witness or obstruction in {root}: {needed}"
    if root == ``constructed_trace then
      for needed in [``FourColor.BoundaryEarRepair.extend,
          ``FourColor.BoundaryFanRepair.extend] do
        unless seen.contains needed do
          throwError m!"Missing actual graph operation in {root}: {needed}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Capped strip transport obstruction: {roots.length} roots; {all.toList.length} declarations."
