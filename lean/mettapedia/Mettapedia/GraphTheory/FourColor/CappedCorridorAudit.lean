import Mettapedia.GraphTheory.FourColor.CappedCorridorCoverage
import Lean.Util.CollectAxioms

/-! Audit the closed capped family, its native base, independent occurrence
supply, strict termination and shared colouring reconstructions. Complete
Four Colour endpoints and finite tube stabilization are excluded. -/

open Lean Elab Command
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let roots : List (Name × List Name) := [
    (``CappedCorridor.vertex_card, [``ZigzagRing.tube_vertex_card]),
    (``CappedCorridor.caps_cutSize, []),
    (``CappedCorridor.base_connected_bridgeless, [``CappedCorridor.caps_cutSize]),
    (``CappedCorridor.caps_isCubic, [``CappedCorridor.caps_dartsAt]),
    (``CappedCorridor.caps_rotationCyclic, []),
    (``CappedCorridor.base_return_five, []),
    (``CappedCorridor.base_five_distinct, []),
    (``CappedCorridor.base_face_count,
      [``CappedCorridor.base_return_five, ``CappedCorridor.base_five_distinct]),
    (``CappedCorridor.base_euler, [``CappedCorridor.base_face_count]),
    (``CappedCorridor.base_class,
      [``CappedCorridor.base_euler, ``CappedCorridor.base_connected_bridgeless]),
    (``CappedCorridor.base_colourable,
      [``CappedCorridor.base_caps_valid, ``OpenTangleClosedWitness.glue]),
    (``CappedCorridor.even_height_colourable,
      [``CappedCorridor.base_colourable, ``ZigzagRing.phaseClosed_reconstruct_many]),
    (``CappedCorridor.literalOccurrence, []),
    (``CappedCorridor.literalOccurrence_rotation, [``CappedCorridor.literalOccurrence]),
    (``CappedCorridor.occurrence, [``CappedCorridor.literalOccurrence]),
    (``CappedCorridor.occurrence_rotation, [``CappedCorridor.literalOccurrence_rotation]),
    (``CappedCorridor.map_class,
      [``CappedCorridor.base_euler, ``ZigzagRing.tube_connected_bridgeless,
       ``OpenTanglePortReplacement.euler_eq_iff_mass]),
    (``CappedCorridor.step_strict, [``CappedCorridor.vertex_card]),
    (``CappedCorridor.two_steps, [``CappedCorridor.map_class]),
    (``CappedCorridor.even_family,
      [``CappedCorridor.map_class, ``CappedCorridor.even_height_colourable]),
    (``CappedCorridor.literal_two_ring_extension, [``ZigzagRing.tube_succ]),
    (``CappedCorridor.right_attachment, [``ZigzagRing.phasePorts]),
    (``CappedCorridor.supplied_occurrence,
      [``CappedCorridor.occurrence, ``CappedCorridor.occurrence_rotation]),
    (``CappedCorridor.successor_branch,
      [``CappedCorridor.map_class, ``CappedCorridor.supplied_occurrence,
       ``ZigzagRing.phaseClosed_reconstruct]),
    (``CappedCorridor.successive_supply,
      [``CappedCorridor.two_steps, ``CappedCorridor.supplied_occurrence]),
    (``CappedCorridor.successive_reconstruction,
      [``ZigzagRing.phaseClosed_reconstruct_twice]),
    (``CappedCorridor.stateSize_eq_vertices, [``CappedCorridor.vertex_card]),
    (``CappedCorridor.step_wellFounded,
      [``CappedCorridor.step_smaller]),
    (``CappedCorridor.closed_family_coverage,
      [``CappedCorridor.even_family, ``CappedCorridor.supplied_occurrence]),
    (``ZigzagTubePhaseGSLT.reconstructionTwice_map,
      [``ZigzagTubePhaseGSLT.reconstructionTwice,
       ``ZigzagTubePhaseGSLT.reconstruction])]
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
  logInfo m!"Closed capped corridor branch: {roots.length} roots; \
    {inspected.toList.length} declarations in the combined dependency closure; \
    complete classical theorem and finite stabilization certificates absent."
