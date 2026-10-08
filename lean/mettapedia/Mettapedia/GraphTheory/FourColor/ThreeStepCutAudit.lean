import Mettapedia.GraphTheory.FourColor.ThreeStepCutReduction
import Lean.Util.CollectAxioms

/-! Audit the raw cut, derived embedding, strict reduction and universal
colouring reconstruction. Complete Four Colour endpoints and finite
tube-stabilization certificates are excluded from the dependency closure. -/

open Lean Elab Command
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let roots : List (Name × List Name) := [
    (``ThreeStepCutRow.Cut.middle_outside,
      [``ThreeStepCutRow.Cut.boundary_vertex_injective,
       ``ThreeStepCutRow.Cut.second_edge]),
    (``ThreeStepCutRow.Cut.vertex_injective,
      [``ThreeStepCutRow.Cut.reflection_impossible,
       ``ThreeStepCutRow.Cut.middle_outside]),
    (``ThreeStepCutRow.Cut.row,
      [``ThreeStepCutRow.Cut.vertex_injective,
       ``ThreeStepCutRow.Cut.output_no_chord,
       ``ThreeStepCutRow.Cut.output_off_row,
       ``ThreeStepCutRow.Cut.dart_fiber]),
    (``ThreeStepCutRow.Cut.row_input,
      [``ThreeStepCutRow.Cut.row]),
    (``ThreeStepCutRow.Cut.twoRows,
      [``ThreeStepCutRow.Cut.row,
       ``TubeSlab.ZigzagSlab.twoRowSlab,
       ``TubeSlab.ZigzagSlab.successor_matching]),
    (``ThreeStepCutRow.Cut.vertex_loss,
      [``TubeSlab.SlabOf.wire_vertex_loss]),
    (``ThreeStepCutRow.Cut.reduction,
      [``ThreeStepCutRow.Cut.row,
       ``TubeSlab.SlabOf.wire_reduction_of_short_end_faces,
       ``TubeSlab.SlabOf.wireTwoShores,
       ``TubeSlab.SlabOf.wire_reconstruct]),
    (``ThreeStepCutRow.Cut.reconstruct,
      [``ThreeStepCutRow.Cut.row,
       ``TubeSlab.SlabOf.wire_reconstruct,
       ``ZigzagRing.ShiftedWiring.Geometry.reconstruct_colour]),
    (``ThreeStepCutRow.Cut.no_hexagonal_cut,
      [``ThreeStepCutRow.Cut.row,
       ``TubeSlab.ZigzagSlab.no_hexagonal_seam,
       ``GoertzelV24TwoEdgeCutMinimality.GraphBackedVertexMinimalTaitCounterexample.smallerColorable])]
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
  logInfo m!"Three-step cut reduction: {roots.length} roots; \
    {inspected.toList.length} declarations in the combined dependency closure; \
    complete classical theorem and finite stabilization certificates absent."
