import MettapediaFourColor.CyclicBandContextQuotient
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.CyclicBandQuotient.map_lift,
    ``FourColor.CyclicBandQuotient.first_fixed,
    ``FourColor.CyclicBandQuotient.last_fixed,
    ``FourColor.CyclicBandQuotient.graph_map,
    ``FourColor.CyclicBandQuotient.initial_connected,
    ``FourColor.CyclicBandQuotient.fibre_connected,
    ``FourColor.CyclicBandContextQuotient.graph_map,
    ``FourColor.CyclicBandContextQuotient.fibre_connected,
    ``FourColor.CyclicBandContextQuotient.vertex_drop,
    ``FourColor.CyclicBandContextQuotient.strict_vertices,
    ``FourColor.CyclicBandContext.colouring,
    ``FourColor.CyclicBandContext.exterior]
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
  logInfo m!"Band quotient and distinct reconstruction: {roots.length} roots; {all.toList.length} declarations."
