import Mettapedia.GraphTheory.FourColor.CappedCorridorCursorDepth
import Lean.Util.CollectAxioms

/-! Audit literal cursor induction, exact internal depth, cap stopping,
geometric whole-tube supply and actual compatible reconstruction. -/

open Lean Elab Command
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let roots : List (Name × List Name) := [
    (``ZigzagRing.CorridorTrace.append,
      [``ZigzagRing.serial_consumed_right_arc, ``ZigzagRing.HexagonReading.left]),
    (``ZigzagRing.ring_trace, []),
    (``ZigzagRing.tube_trace, [``ZigzagRing.CorridorTrace.append]),
    (``ZigzagRing.CorridorTrace.phase, [``ZigzagRing.HexagonReading.reindex]),
    (``ZigzagRing.phasedTube_trace,
      [``ZigzagRing.tube_trace, ``ZigzagRing.CorridorTrace.phase]),
    (``CappedCorridor.literal_cursor_output, [``CappedCorridor.literalCursor_step]),
    (``CappedCorridor.literal_cursor_depth,
      [``CappedCorridor.literal_cursor_output, ``CappedCorridor.hexagon_reading_face]),
    (``CappedCorridor.literal_cursor_stop,
      [``CappedCorridor.literal_cursor_output, ``CappedCorridor.tube_port_face_five]),
    (``CappedCorridor.map_cursor_depth,
      [``ZigzagRing.phasedTube_trace, ``CappedCorridor.literal_cursor_depth]),
    (``CappedCorridor.map_cursor_stop,
      [``ZigzagRing.phasedTube_trace, ``CappedCorridor.literal_cursor_stop]),
    (``CappedCorridor.map_recognized_tube,
      [``CappedCorridor.map_cursor_depth, ``CappedCorridor.map_short_faces,
       ``ThreeStepCutRow.Cut.literal_tube_of_depth]),
    (``CappedCorridor.successive_cursor_depth, [``CappedCorridor.map_cursor_depth]),
    (``CappedCorridor.map_facial_reconstruction,
      [``CappedCorridor.map_cursor_depth, ``CappedCorridor.map_class,
       ``ThreeStepCutRow.Cut.two_step_reconstruction_of_depth]),
    (``CappedCorridor.recognized_family_coverage,
      [``CappedCorridor.closed_family_coverage, ``CappedCorridor.map_recognized_tube]),
    (``CappedCorridor.local_reduction,
      [``CappedCorridor.local_deletion_stars, ``CappedCorridor.successor_branch]),
    (``CappedCorridor.local_deletion_twice, [``SerialTwoRowDeletion.RetainedStars.comp]),
    (``CappedCorridor.successive_reconstruction,
      [``ZigzagRing.phaseClosed_reconstruct_twice]),
    (``CappedCorridor.step_wellFounded, [``CappedCorridor.step_smaller])]
  let forbidden : List Name := [
    `FourColor, `MettapediaFourColor, `Lean.ofReduceBool,
    `Mettapedia.GraphTheory.FourColor.GoertzelV24FiveTubeExclusion,
    `Mettapedia.GraphTheory.FourColor.ZigzagRing.five_tube_normalize,
    `Mettapedia.GraphTheory.FourColor.ZigzagRing.tube_support_eq,
    `Mettapedia.GraphTheory.FourColor.ZigzagRing.transfer_adjacent_of_stabilizes,
    `Mettapedia.GraphTheory.FourColor.ZigzagRing.full_transfer_after_word_bound]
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
  logInfo m!"Capped corridor cursor and reconstruction: {roots.length} roots; \
    {inspected.toList.length} declarations in the combined dependency closure; \
    complete classical theorem and finite stabilization certificates absent."
