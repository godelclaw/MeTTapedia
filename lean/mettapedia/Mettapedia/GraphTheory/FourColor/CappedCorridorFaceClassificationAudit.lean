import Mettapedia.GraphTheory.FourColor.CappedCorridorFacialRecognition
import Lean.Util.CollectAxioms

/-! Audit complete structural facial classification and its actual row
consumer. Complete colouring endpoints and finite tube tables are absent. -/

open Lean Elab Command
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let roots : List (Name × List Name) := [
    (``ExactFacialCycle.card_of_cycle_at, [``ExactFacialCycle.card_of_cycle]),
    (``ZigzagRing.HexagonReading.left, [``ZigzagRing.serial_face_left]),
    (``ZigzagRing.HexagonReading.right, [``ZigzagRing.serial_face_right]),
    (``ZigzagRing.serial_open_face_shape, [``ZigzagRing.seamCycle_step]),
    (``ZigzagRing.ring_open_face_shape, []),
    (``ZigzagRing.tube_open_face_shape, [``ZigzagRing.serial_open_face_shape]),
    (``ZigzagRing.open_face_shape_reindex, [``TwoSidedBoundaryJoint.phi_map]),
    (``ZigzagRing.phasedTube_open_face_shape,
      [``ZigzagRing.tube_open_face_shape, ``ZigzagRing.open_face_shape_reindex]),
    (``CappedCorridor.interfaceCycle_distinct, []),
    (``CappedCorridor.interfaceCycle_step, []),
    (``CappedCorridor.interface_face_five,
      [``CappedCorridor.interfaceCycle_distinct, ``CappedCorridor.interfaceCycle_step]),
    (``CappedCorridor.left_cap_face, [``ExactFacialCycle.card_of_cycle]),
    (``CappedCorridor.right_cap_face, [``ExactFacialCycle.card_of_cycle]),
    (``CappedCorridor.hexagon_reading_face, [``ExactFacialCycle.card_of_cycle_at]),
    (``CappedCorridor.literal_face_lengths,
      [``CappedCorridor.boundary_arc_face_five, ``CappedCorridor.hexagon_reading_face]),
    (``CappedCorridor.map_short_faces,
      [``CappedCorridor.literal_face_lengths, ``ZigzagRing.phasedTube_open_face_shape]),
    (``CappedCorridor.successive_short_faces, [``CappedCorridor.map_short_faces]),
    (``CappedCorridor.facialRow,
      [``ThreeStepCutRow.Cut.row, ``CappedCorridor.map_short_faces,
       ``CappedCorridor.raw_cut_cubic_guard]),
    (``CappedCorridor.facialRow_rotation, [``ThreeStepCutRow.Cut.row_rotation]),
    (``CappedCorridor.facialRow_input, [``ThreeStepCutRow.Cut.row_input]),
    (``CappedCorridor.facial_row_after_deletion,
      [``CappedCorridor.local_reduction, ``CappedCorridor.facialRow_rotation]),
    (``CappedCorridor.successive_facial_rows, [``CappedCorridor.facialRow_rotation]),
    (``CappedCorridor.facial_family_coverage,
      [``CappedCorridor.closed_family_coverage, ``CappedCorridor.map_short_faces,
       ``CappedCorridor.facialRow_input])]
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
  logInfo m!"Capped corridor complete face classification: {roots.length} roots; \
    {inspected.toList.length} declarations in the combined dependency closure; \
    complete classical theorem and finite stabilization certificates absent."
