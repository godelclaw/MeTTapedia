import Mettapedia.GraphTheory.FourColor.StoppedRowChordedRepair
import Mettapedia.GraphTheory.FourColor.StoppedRowResidualRepair
import Lean.Util.CollectAxioms

/-! The two finite consumers retain literal deletion, actual smaller-map
inputs, shared physical stages and the same final retained observations.
They do not establish a universal repair selector or geometric supply. -/

open Lean Elab Command
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let roots : List (Name × List Name) := [
    (``StoppedRowCommandCheck.starProper_local, []),
    (``StoppedRowCommandCheck.pullback_proper,
      [``StoppedRowCommandCheck.starProper_local]),
    (``StoppedRowCommandCheck.stage_physical,
      [``RotationPatchCommands.admitted_physical]),
    (``StoppedRowCommandCheck.literal_deletion_strict, []),
    (``StoppedRowCommandCheck.embedding_injective, []),
    (``StoppedRowCommandCheck.intact_mate_preserved, []),
    (``StoppedRowCommandConsumers.ChordedC32.repair_result,
      [``StoppedRowCommandConsumers.ChordedC32.literal_deletion,
       ``StoppedRowCommandConsumers.ChordedC32.incidence,
       ``StoppedRowCommandConsumers.ChordedC32.smaller_tait,
       ``StoppedRowCommandConsumers.ChordedC32.stage1,
       ``StoppedRowCommandConsumers.ChordedC32.stage2,
       ``StoppedRowCommandConsumers.ChordedC32.stage3,
       ``StoppedRowCommandConsumers.ChordedC32.retained_reconstruction,
       ``StoppedRowCommandCheck.pullback_proper,
       ``StoppedRowCommandCheck.stage_physical,
       ``RotationPatchCommands.admitted_proper,
       ``StoppedRowCommandCheck.literal_deletion_strict]),
    (``StoppedRowCommandConsumers.Residual228.repair_result,
      [``StoppedRowCommandConsumers.Residual228.literal_deletion,
       ``StoppedRowCommandConsumers.Residual228.incidence,
       ``StoppedRowCommandConsumers.Residual228.smaller_tait,
       ``StoppedRowCommandConsumers.Residual228.stage1,
       ``StoppedRowCommandConsumers.Residual228.stage2,
       ``StoppedRowCommandConsumers.Residual228.retained_reconstruction,
       ``StoppedRowCommandCheck.pullback_proper,
       ``StoppedRowCommandCheck.stage_physical,
       ``RotationPatchCommands.admitted_proper,
       ``StoppedRowCommandCheck.literal_deletion_strict])]
  let forbidden : List Name := [
    `FourColor, `MettapediaFourColor, `Lean.ofReduceBool,
    `Mettapedia.GraphTheory.FourColor.DualTruncateColoring,
    `Mettapedia.GraphTheory.FourColor.DualTruncateResidualCertificates.Residual2.target_tait,
    `Mettapedia.GraphTheory.FourColor.GoertzelV24FiveTubeExclusion,
    `Mettapedia.GraphTheory.FourColor.ZigzagRing.five_tube_normalize,
    `Mettapedia.GraphTheory.FourColor.ZigzagRing.tube_support_eq]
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
    let axioms ← liftCoreM <| collectAxioms root
    for name in axioms do
      unless allowed.contains name do
        throwError m!"Unexpected axiom in {root}: {name}"
    logInfo m!"Audited {root}: {axioms.toList}"
  logInfo m!"Stopped-row commands: {roots.length} roots; \
    {inspected.toList.length} declarations in the combined dependency closure; \
    complete Four Colour, imported source colourings and finite tube stabilization absent."
