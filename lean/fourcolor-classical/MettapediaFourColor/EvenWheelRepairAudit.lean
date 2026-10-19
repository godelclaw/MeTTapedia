import MettapediaFourColor.EvenWheelConsumers
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.EvenWheelListRepair.cut_repair,
    ``FourColor.EvenWheelListRepair.repair,
    ``FourColor.EvenWheelJointRepair.quotient_surjective,
    ``FourColor.EvenWheelJointRepair.contracted_cluster_connected,
    ``FourColor.EvenWheelJointRepair.retained_proper,
    ``FourColor.EvenWheelJointRepair.reconstruct,
    ``FourColor.EvenWheelJointRepair.strict_descent,
    ``FourColor.EvenWheelConsumers.Six.repairs,
    ``FourColor.EvenWheelConsumers.Six.contracted_connected,
    ``FourColor.EvenWheelConsumers.Six.strict,
    ``FourColor.EvenWheelConsumers.Six.hub_degree,
    ``FourColor.EvenWheelConsumers.Six.petal_degrees,
    ``FourColor.EvenWheelConsumers.Eight.repairs,
    ``FourColor.EvenWheelConsumers.Eight.contracted_connected,
    ``FourColor.EvenWheelConsumers.Eight.strict,
    ``FourColor.EvenWheelConsumers.Eight.hub_degree,
    ``FourColor.EvenWheelConsumers.Eight.petal_degrees]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.Bulk,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.DiamondProfileData,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `FourColor.check_reducible_valid, `FourColor.check_reducible_valid_num,
    `FourColor.check_reducible_valid_at]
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
    if root == ``FourColor.EvenWheelConsumers.Six.repairs ||
        root == ``FourColor.EvenWheelConsumers.Eight.repairs then
      for needed in [``FourColor.EvenWheelJointRepair.reconstruct,
          ``FourColor.EvenWheelListRepair.repair] do
        unless seen.contains needed do
          throwError m!"Missing shared reconstruction argument in {root}: {needed}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Even-wheel joint reconstruction: {roots.length} roots; \
    {all.toList.length} declarations."
