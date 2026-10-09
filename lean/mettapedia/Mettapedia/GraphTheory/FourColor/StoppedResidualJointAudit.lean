import Mettapedia.GraphTheory.FourColor.StoppedResidualJointRepair
import Lean.Util.CollectAxioms

/-! Audit original retained-field transport, the physical joint history,
native terminal closure and the independently recognized family branch.
The source colouring and seven finite commands are explicit base costs.
-/

open Lean Elab Command
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let roots : List (Name × List Name) := [
    (``OriginalCapShortReturns.open_field,
      [``OriginalCapShortReturns.reading_vertex, ``OriginalCapShortReturns.reading_injective]),
    (``StoppedResidualJointRepair.stage1, []),
    (``StoppedResidualJointRepair.stage2, []),
    (``StoppedResidualJointRepair.stage3, []),
    (``StoppedResidualJointRepair.stage4, []),
    (``StoppedResidualJointRepair.stage5, []),
    (``StoppedResidualJointRepair.stage6, []),
    (``StoppedResidualJointRepair.stage7, []),
    (``StoppedResidualJointRepair.proper7, [``RotationPatchCommands.admitted_proper]),
    (``StoppedResidualJointRepair.physical_history,
      [``StoppedRowCommandCheck.stage_physical, ``RotationPatchCommands.admitted_physical]),
    (``StoppedResidualJointRepair.native_joint, []),
    (``StoppedResidualJointRepair.cap_proper,
      [``OriginalCapShortReturns.open_field, ``StoppedResidualJointRepair.proper7]),
    (``StoppedResidualJointRepair.terminal_colorable,
      [``JointStoppingSeamReduction.terminal_colour,
       ``StoppedResidualJointRepair.cap_proper, ``StoppedResidualJointRepair.native_joint]),
    (``StoppedResidualJointRepair.source_colorable,
      [``StoppedJointSeam.Residual.reducing_stop, ``StoppedResidualJointRepair.terminal_colorable]),
    (``StoppedResidualJointRepair.aligned_odd_height_colorable,
      [``ZigzagRing.phaseClosed_reconstruct_many,
       ``StoppedResidualJointRepair.terminal_colorable]),
    (``StoppedResidualJointRepair.recognized_odd_branch,
      [``StoppedResidualCorridor.occurrence, ``StoppedResidualCorridor.occurrence_rotation,
       ``StoppedResidualJointRepair.aligned_odd_height_colorable]),
    (``StoppedResidualJointRepair.odd_branch_vertices, [])]
  let forbidden : List Name := [
    `sorryAx, `Lean.ofReduceBool, `FourColor, `MettapediaFourColor,
    `Mettapedia.GraphTheory.Basic,
    `Mettapedia.GraphTheory.FourColor.StoppedRowCommandConsumers.Residual228.repair_result,
    `Mettapedia.GraphTheory.FourColor.StoppedRowCommandConsumers.Residual228.stage1,
    `Mettapedia.GraphTheory.FourColor.StoppedRowCommandConsumers.Residual228.stage2,
    `Mettapedia.GraphTheory.FourColor.StoppedRowCommandConsumers.Residual228.smallWord,
    `Mettapedia.GraphTheory.FourColor.StoppedRowCommandConsumers.Residual228.output1,
    `Mettapedia.GraphTheory.FourColor.StoppedRowCommandConsumers.Residual228.output2,
    `Mettapedia.GraphTheory.FourColor.StoppedRowCommandConsumers.Residual228.reconstructed,
    `Mettapedia.GraphTheory.FourColor.StoppedRowCommandConsumers.Residual228.reconstructed_tait]
  let mut inspected : NameSet := {}
  for (root, required) in roots do
    let mut seen : NameSet := {}
    let mut todo := [root]
    while !todo.isEmpty do
      let name := todo.head!
      todo := todo.tail!
      if !seen.contains name then
        seen := seen.insert name
        inspected := inspected.insert name
        if let some info := env.find? name then
          todo := info.getUsedConstantsAsSet.toList ++ todo
    for name in required do
      unless seen.contains name do
        throwError m!"Required dependency {name} is absent from {root}"
    for name in seen.toList do
      if forbidden.any (·.isPrefixOf name) then
        throwError m!"Forbidden dependency in {root}: {name}"
      if root == ``OriginalCapShortReturns.open_field &&
          (`Mettapedia.GraphTheory.FourColor.StoppedRowCommandConsumers).isPrefixOf name then
        throwError m!"Generic retained-field transport uses a source fixture: {name}"
    let axioms ← liftCoreM <| collectAxioms root
    for name in axioms do
      unless allowed.contains name do
        throwError m!"Unexpected axiom in {root}: {name}"
    logInfo m!"Audited {root}: {axioms.toList}"
  logInfo m!"Residual joint repair: {roots.length} roots; \
    {inspected.toList.length} declarations in the combined dependency closure; \
    complete Four Colour and previous supplied repair histories absent; \
    one existing source word and seven finite commands remain at the native base."
