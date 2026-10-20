import MettapediaFourColor.EvenWheelNativeConsumers
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.EvenWheelAttachmentReading.paired_free,
    ``FourColor.EvenWheelAttachmentReading.free_on_boundary,
    ``FourColor.EvenWheelAttachmentReading.free_not_retained,
    ``FourColor.EvenWheelAttachmentReading.attachments,
    ``FourColor.EvenWheelAmbientModel.evaluate_injective,
    ``FourColor.EvenWheelAmbientModel.evaluate_surjective,
    ``FourColor.EvenWheelAmbientModel.iso,
    ``FourColor.EvenWheelNativeRepair.independent,
    ``FourColor.EvenWheelNativeRepair.free_attached,
    ``FourColor.EvenWheelNativeRepair.free_outside,
    ``FourColor.EvenWheelNativeRepair.attachments,
    ``FourColor.EvenWheelNativeRepair.paired_free,
    ``FourColor.EvenWheelNativeRepair.quotient_surjective,
    ``FourColor.EvenWheelNativeRepair.source_eq,
    ``FourColor.EvenWheelNativeRepair.reconstruct,
    ``FourColor.EvenWheelNativeRepair.strict_descent,
    ``FourColor.EvenWheelNativeRepair.contracted_connected,
    ``FourColor.EvenWheelNativeConsumers.Six.reconstruct,
    ``FourColor.EvenWheelNativeConsumers.Six.strict_descent,
    ``FourColor.EvenWheelNativeConsumers.Six.contracted_connected,
    ``FourColor.EvenWheelNativeConsumers.Eight.reconstruct,
    ``FourColor.EvenWheelNativeConsumers.Eight.strict_descent,
    ``FourColor.EvenWheelNativeConsumers.Eight.contracted_connected]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.Bulk,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.P2Replay62,
    `FourColor.DiamondProfileData, `FourColor.WheelRepairData,
    `FourColor.ExceptionalRepairData, `FourColor.check_reducible_valid,
    `FourColor.check_reducible_valid_num, `FourColor.check_reducible_valid_at]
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
    if root == ``FourColor.EvenWheelNativeConsumers.Six.reconstruct ||
        root == ``FourColor.EvenWheelNativeConsumers.Eight.reconstruct then
      for needed in [``FourColor.EvenWheelNativeRepair.reconstruct,
          ``FourColor.EvenWheelJointRepair.reconstruct,
          ``FourColor.EvenWheelListRepair.repair,
          ``FourColor.EvenWheelAmbientModel.iso,
          ``FourColor.EvenWheelAttachmentReading.attachments,
          ``FourColor.EvenWheelAttachmentReading.free_not_retained,
          ``FourColor.EvenWheelIndependentHats.retained_independent,
          ``FourColor.InducedFiveCycleFilling.common_neighbor] do
        unless seen.contains needed do
          throwError m!"Missing joint geometry or reconstruction in {root}: {needed}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Native even-wheel reconstruction: {roots.length} roots; \
    {all.toList.length} declarations."
