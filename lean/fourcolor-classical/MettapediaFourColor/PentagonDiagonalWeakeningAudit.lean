import MettapediaFourColor.PentagonWeakeningConsumers
import Lean.Util.CollectAxioms

open Lean Elab Command FourColor.PentagonDiagonalWeakening

run_cmd do
  let env ← getEnv
  let roots := [``separated_of_bridge, ``release, ``reconstruct_of_bridge,
    ``separated_of_acyclic, ``fourth_guard, ``repeated_guard,
    ``normalized_repair, ``repair, ``reconstruct, ``strict_descent,
    ``FourColor.PentagonWeakeningConsumers.First.forestFD,
    ``FourColor.PentagonWeakeningConsumers.First.forestFU,
    ``FourColor.PentagonWeakeningConsumers.First.repairs,
    ``FourColor.PentagonWeakeningConsumers.Second.forestFD,
    ``FourColor.PentagonWeakeningConsumers.Second.forestFU,
    ``FourColor.PentagonWeakeningConsumers.Second.repairs,
    ``FourColor.PentagonWeakeningConsumers.Second.strict_descent]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.Bulk,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.DiamondProfileData,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `FourColor.TriangleStripStrictRepair.partialHistory,
    `FourColor.TriangleStripStrictRepair.restored]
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
    if root == ``FourColor.PentagonWeakeningConsumers.First.repairs ||
        root == ``FourColor.PentagonWeakeningConsumers.Second.repairs then
      for needed in [``reconstruct, ``repair, ``separated_of_bridge, ``release] do
        unless seen.contains needed do
          throwError m!"Missing shared repair argument in {root}: {needed}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Pentagon diagonal weakening: {roots.length} roots; {all.toList.length} declarations."
