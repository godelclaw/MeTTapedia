import MettapediaFourColor.ReferenceEvenWheelExclusion
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.ReferenceEvenWheelExclusion.dart_count,
    ``FourColor.ReferenceEvenWheelExclusion.exclude]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.Bulk,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.P2Replay62,
    `FourColor.DiamondProfileData, `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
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
    if root == ``FourColor.ReferenceEvenWheelExclusion.exclude then
      for needed in [``FourColor.ReferenceRotationRealization.minimal_graphbacked,
          ``FourColor.EvenWheelCarrierRepair.smaller_counterexample,
          ``FourColor.EvenWheelCarrierRepair.reconstruct,
          ``FourColor.ReferenceEvenWheelExclusion.dart_count,
          ``FourColor.Hypermap.MinimalCounterExample.minimal] do
        unless seen.contains needed do
          throwError m!"Missing actual reference induction argument: {needed}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Reference wheel exclusion: {roots.length} roots; {all.toList.length} declarations."
