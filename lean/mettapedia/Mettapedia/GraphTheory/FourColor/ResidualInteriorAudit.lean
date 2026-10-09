import Mettapedia.GraphTheory.FourColor.ResidualInteriorStopping
import Lean.Util.CollectAxioms

/-! Audit the literal interior exchange, protected stopping geometry,
universal reconstruction and native unbounded-height consumer. The generic
exchange laws must be independent of all source fixtures. The native base
retains the existing source word and seven common repair commands.
-/

open Lean Elab Command
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let roots : List (Name × List Name) := [
    (``FourPortInteriorReplacement.same_return, []),
    (``FourPortInteriorReplacement.same_mass, []),
    (``FourPortInteriorReplacement.exchange_proper, []),
    (``FourPortInteriorReplacement.class_preserved,
      [``OpenTangleReplacementClass.mapClass]),
    (``FourPortInteriorReplacement.carry_witness,
      [``FourPortInteriorReplacement.exchange_proper, ``OpenTangleClosedWitness.glueOpen]),
    (``ResidualInteriorExchange.occurrence, [``OpenTangleIsomorphism.ofRetainedDarts]),
    (``ResidualInteriorExchange.outside_connected,
      [``ResidualInteriorExchange.outside_parent_checked]),
    (``ResidualInteriorExchange.source_colour_transport,
      [``FourPortInteriorReplacement.carry_witness]),
    (``ResidualInteriorStopGeometry.realized_class,
      [``FourPortInteriorReplacement.class_preserved]),
    (``ResidualInteriorStopGeometry.raw_returns,
      [``ResidualInteriorStopGeometry.protected_paths]),
    (``ResidualInteriorStopGeometry.retained_field,
      [``ResidualInteriorStopGeometry.vertex_swap]),
    (``ResidualInteriorCorridor.occurrence,
      [``OpenTangleIsomorphism.ofRetainedDarts, ``ResidualInteriorCorridor.inside_original]),
    (``ResidualInteriorCorridor.map_class,
      [``ResidualInteriorStopGeometry.realized_class]),
    (``ResidualInteriorCorridor.port_return,
      [``ResidualInteriorStopGeometry.raw_returns, ``OriginalCapShortReturns.port_return]),
    (``ResidualInteriorCorridor.shore,
      [``ResidualInteriorStopGeometry.shore_original]),
    (``ResidualInteriorStopping.reducing_stop,
      [``JointStoppingSeamReduction.reducing_stop, ``ResidualInteriorCorridor.port_return]),
    (``ResidualInteriorStopping.two_deletions,
      [``ResidualInteriorStopping.reducing_stop, ``ResidualInteriorStopping.local_deletion]),
    (``ResidualInteriorStopping.two_reconstructions,
      [``ResidualInteriorStopping.reducing_stop, ``ResidualInteriorStopping.local_reduction]),
    (``ResidualInteriorStopping.cap_proper,
      [``OriginalCapShortReturns.open_field, ``ResidualInteriorStopGeometry.native_retained_field]),
    (``ResidualInteriorStopping.terminal_colorable,
      [``JointStoppingSeamReduction.terminal_colour, ``ResidualInteriorStopping.native_joint]),
    (``ResidualInteriorStopping.recognized_odd_branch,
      [``ResidualInteriorCorridor.slab, ``ResidualInteriorCorridor.slab_rotation,
       ``ResidualInteriorStopping.aligned_odd_height_colorable]),
    (``ResidualInteriorStopping.odd_branch_vertices, [])]
  let forbidden : List Name := [
    `sorryAx, `Lean.ofReduceBool, `FourColor, `MettapediaFourColor,
    `Mettapedia.GraphTheory.Basic,
    `Mettapedia.GraphTheory.FourColor.StoppedRowCommandConsumers.Residual228.repair_result,
    `Mettapedia.GraphTheory.FourColor.StoppedRowCommandConsumers.Residual228.stage1,
    `Mettapedia.GraphTheory.FourColor.StoppedRowCommandConsumers.Residual228.stage2,
    `Mettapedia.GraphTheory.FourColor.StoppedRowCommandConsumers.Residual228.smallWord,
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
      if (`Mettapedia.GraphTheory.FourColor.FourPortInteriorReplacement).isPrefixOf root &&
          ((`Mettapedia.GraphTheory.FourColor.StoppedRowCommandConsumers).isPrefixOf name ||
           (`Mettapedia.GraphTheory.FourColor.StoppedResidual).isPrefixOf name) then
        throwError m!"Generic exchange uses a fixture: {name}"
    let axioms ← liftCoreM <| collectAxioms root
    for name in axioms do
      unless allowed.contains name do
        throwError m!"Unexpected axiom in {root}: {name}"
    logInfo m!"Audited {root}: {axioms.toList}"
  logInfo m!"Residual interior exchange: {roots.length} roots; \
    {inspected.toList.length} declarations in the combined dependency closure; \
    complete Four Colour and earlier supplied repair histories absent; \
    original source word and common seven-command native history retained."
