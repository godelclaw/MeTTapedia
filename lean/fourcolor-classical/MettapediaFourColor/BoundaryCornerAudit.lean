import MettapediaFourColor.BoundaryCornerSupply
import MettapediaFourColor.NeutralStripTransition
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.BoundaryCornerExchange.supplied_target,
    ``FourColor.BoundaryCornerExchange.independent,
    ``FourColor.BoundaryCornerExchange.proper,
    ``FourColor.BoundaryCornerExchange.unchanged,
    ``FourColor.BoundaryCornerSupply.supplied_corner,
    ``FourColor.BoundaryCornerSupply.spherical_corner,
    ``FourColor.NeutralStripTransition.colouring,
    ``FourColor.NeutralStripTransition.original,
    ``FourColor.NeutralStripTransition.neutral,
    ``FourColor.NeutralStripTransition.rails]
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
  logInfo m!"Geometric exterior corner exchange and neutral strip transition: \
    {roots.length} roots; {all.toList.length} declarations."
