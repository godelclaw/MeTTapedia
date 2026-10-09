import Mettapedia.GraphTheory.FourColor.StoppedResidualCoverage
import Lean.Util.CollectAxioms

/-! Literal whole-ring reductions preserve geometry and shared colouring
witnesses. Native coverage uses one checked terminal source only at the
phase-aligned base; generic reductions and occurrence supply do not use it.
-/

open Lean Elab Command
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let roots : List (Name × List Name) := [
    (``LiteralCapSlab.occurrence, []),
    (``LiteralCapSlab.occurrence_rotation, []),
    (``ZigzagRing.phaseClosed_retainedStars,
      [``SerialTwoRowDeletion.retainedStars]),
    (``ZigzagRing.phaseClosed_literal_reduction,
      [``ZigzagRing.phaseClosed_retainedStars,
       ``ZigzagRing.phaseClosed_class, ``ZigzagRing.phaseClosed_reconstruct]),
    (``StoppedResidualRingOccurrence.occurrence,
      [``StoppedResidualRingOccurrence.incidence_checked,
       ``StoppedResidualRingOccurrence.dart_left_inverse,
       ``StoppedResidualRingOccurrence.vertex_left_inverse,
       ``OpenTangleIsomorphism.ofRetainedDarts]),
    (``StoppedResidualRingOccurrence.matching_literal,
      [``StoppedResidualRingOccurrence.raw_port_checked]),
    (``StoppedResidualRingOccurrence.assembly_rotation, []),
    (``StoppedResidualCorridor.base_class,
      [``StoppedRowResidualGeometry.Source.map_class,
       ``GoertzelV24OpenTangleBoundaryReindexColor.reindexedLeftComposite_class]),
    (``StoppedResidualCorridor.map_class,
      [``StoppedResidualCorridor.base_class, ``ZigzagRing.phaseClosed_class]),
    (``StoppedResidualCorridor.vertex_count, []),
    (``StoppedResidualCorridor.strict_decrease,
      [``StoppedResidualCorridor.vertex_count]),
    (``StoppedResidualCorridor.local_deletion,
      [``ZigzagRing.phaseClosed_retainedStars]),
    (``StoppedResidualCorridor.local_reduction,
      [``ZigzagRing.phaseClosed_literal_reduction,
       ``StoppedResidualCorridor.strict_decrease]),
    (``StoppedResidualCorridor.two_deletions,
      [``SerialTwoRowDeletion.RetainedStars.comp]),
    (``StoppedResidualCorridor.two_reconstructions,
      [``ZigzagRing.phaseClosed_reconstruct_twice]),
    (``StoppedResidualCorridor.occurrence,
      [``LiteralCapSlab.occurrence, ``StoppedResidualCorridor.cap_edges,
       ``StoppedResidualCorridor.cap_ports_checked,
       ``StoppedResidualRingOccurrence.matching_literal]),
    (``StoppedResidualCorridor.occurrence_rotation,
      [``LiteralCapSlab.occurrence_rotation]),
    (``StoppedResidualCorridor.terminal_transport,
      [``OpenTangleVertexOccurrence.colorable_iff]),
    (``StoppedResidualCorridor.terminal_colorable,
      [``StoppedRowCommandConsumers.Residual228.reconstructed_tait]),
    (``StoppedResidualCorridor.terminal_from_smaller,
      [``StoppedCapUniversalRepair.every_smaller_colouring]),
    (``StoppedResidualCorridor.recognized_aligned_branch,
      [``StoppedResidualCorridor.occurrence, ``StoppedResidualCorridor.map_class,
       ``StoppedResidualCorridor.terminal_colorable,
       ``ZigzagRing.phaseClosed_reconstruct_many]),
    (``StoppedResidualCorridor.unbounded_branch,
      [``StoppedResidualCorridor.aligned_even_height_colorable])]
  let terminalConsumers : List Name := [
    ``StoppedResidualCorridor.terminal_colorable,
    ``StoppedResidualCorridor.terminal_from_smaller,
    ``StoppedResidualCorridor.recognized_aligned_branch,
    ``StoppedResidualCorridor.unbounded_branch]
  let forbidden : List Name := [
    `FourColor, `MettapediaFourColor, `Lean.ofReduceBool,
    `Mettapedia.GraphTheory.FourColor.GoertzelV24FiveTubeExclusion,
    `Mettapedia.GraphTheory.FourColor.ZigzagRing.five_tube_normalize,
    `Mettapedia.GraphTheory.FourColor.ZigzagRing.tube_support_eq,
    `Mettapedia.GraphTheory.FourColor.StoppedRowCommandConsumers.ChordedC32,
    `Mettapedia.GraphTheory.FourColor.StoppedRowCommandConsumers.Residual228.smaller_tait,
    `Mettapedia.GraphTheory.FourColor.StoppedRowCommandConsumers.Residual228.smaller_proper,
    `Mettapedia.GraphTheory.FourColor.StoppedRowCommandConsumers.Residual228.stage1,
    `Mettapedia.GraphTheory.FourColor.StoppedRowCommandConsumers.Residual228.stage2,
    `Mettapedia.GraphTheory.FourColor.StoppedRowCommandConsumers.Residual228.repair_result,
    `Mettapedia.GraphTheory.FourColor.StoppedRowCommandConsumers.Residual228.retained_reconstruction]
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
      if !terminalConsumers.contains root &&
          name == ``StoppedRowCommandConsumers.Residual228.reconstructed_tait then
        throwError m!"Generic theorem {root} uses the fixed terminal witness"
    let axioms ← liftCoreM <| collectAxioms root
    for name in axioms do
      unless allowed.contains name do
        throwError m!"Unexpected axiom in {root}: {name}"
    logInfo m!"Audited {root}: {axioms.toList}"
  logInfo m!"Residual whole-ring coverage: {roots.length} roots; \
    {inspected.toList.length} declarations in the combined dependency closure; \
    complete Four Colour and supplied input repairs absent; \
    the existing source witness is confined to terminal consumers."
