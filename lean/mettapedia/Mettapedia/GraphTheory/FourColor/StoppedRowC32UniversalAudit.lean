import Mettapedia.GraphTheory.FourColor.StoppedRowC32UniversalRepair
import Lean.Util.CollectAxioms

/-! Universal input classification and repair are checked on the actual
literal stopping map. The dependency audit excludes an imported complete
colouring theorem and the earlier single-colouring repair consumers. -/

open Lean Elab Command
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let roots : List (Name × List Name) := [
    (``StoppedRowColourTransport.normalizer_exists, []),
    (``StoppedRowColourTransport.conjugate_pair, []),
    (``StoppedRowColourTransport.threeCommands_relabel,
      [``StoppedRowColourTransport.admitted_relabel]),
    (``StoppedRowC32Classification.complete,
      [``StoppedRowC32Classification.normalized_complete,
       ``StoppedRowColourTransport.normalizer_exists]),
    (``StoppedRowC32Classification.canonical_proper, []),
    (``StoppedRowC32Selector.selector_checked,
      [``StoppedRowC32Selector.command, ``StoppedRowC32Selector.flags,
       ``StoppedRowC32Selector.reconstructed]),
    (``StoppedRowC32UniversalRepair.normalized_three_commands,
      [``StoppedRowC32Selector.selector_checked]),
    (``StoppedRowC32UniversalRepair.universal_repair,
      [``StoppedRowC32Classification.complete,
       ``StoppedRowC32UniversalRepair.normalized_three_commands,
       ``StoppedRowColourTransport.threeCommands_relabel]),
    (``StoppedRowC32UniversalRepair.every_smaller_colouring,
      [``StoppedRowC32UniversalRepair.universal_repair,
       ``StoppedRowColourTransport.starProper_of_tait,
       ``RotationPatchCommands.colouringOfLocal_tait]),
    (``StoppedRowC32UniversalRepair.physical_reconstruction,
      [``StoppedRowC32UniversalRepair.every_smaller_colouring,
       ``StoppedRowCommandCheck.stage_physical]),
    (``StoppedRowC32UniversalRepair.reducing_stop,
      [``StoppedRowCommandConsumers.ChordedC32.literal_deletion,
       ``StoppedRowCommandConsumers.ChordedC32.strict_decrease,
       ``StoppedRowC32UniversalRepair.every_smaller_colouring])]
  let forbidden : List Name := [
    `FourColor, `MettapediaFourColor, `Lean.ofReduceBool,
    `Mettapedia.GraphTheory.FourColor.DualTruncateColoring,
    `Mettapedia.GraphTheory.FourColor.DualTruncateResidualCertificates.Residual2.target_tait,
    `Mettapedia.GraphTheory.FourColor.GoertzelV24FiveTubeExclusion,
    `Mettapedia.GraphTheory.FourColor.ZigzagRing.five_tube_normalize,
    `Mettapedia.GraphTheory.FourColor.ZigzagRing.tube_support_eq,
    `Mettapedia.GraphTheory.FourColor.StoppedRowCommandConsumers.ChordedC32.smaller_tait,
    `Mettapedia.GraphTheory.FourColor.StoppedRowCommandConsumers.ChordedC32.reconstructed_tait,
    `Mettapedia.GraphTheory.FourColor.StoppedRowCommandConsumers.ChordedC32.repair_result,
    `Mettapedia.GraphTheory.FourColor.StoppedRowCommandConsumers.Residual228.repair_result]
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
  logInfo m!"Universal stopped-row repair: {roots.length} roots; \
    {inspected.toList.length} declarations in the combined dependency closure; \
    complete Four Colour, supplied-colouring repair consumers and finite tube stabilization absent."
