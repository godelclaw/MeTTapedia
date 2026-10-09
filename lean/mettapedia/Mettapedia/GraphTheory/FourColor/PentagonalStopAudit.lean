import Mettapedia.GraphTheory.FourColor.PentagonalStopCoverage
import Lean.Util.CollectAxioms

/-! Dependency audit of exact pentagonal closing and the actual reduction
alternative. The pentagonal outcome is not asserted to be reducible. -/

open Lean Elab Command
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let roots : List (Name × List Name) := [
    (``TubeSlab.ZigzagSlab.pentagonal_collar_two_steps,
      [``TubeSlab.ZigzagSlab.output_three_steps]),
    (``TubeSlab.ZigzagSlab.pentagonal_collar_join,
      [``TubeSlab.ZigzagSlab.pentagonal_collar_two_steps]),
    (``TubeSlab.ZigzagSlab.pentagonal_iff_collar_join,
      [``TubeSlab.ZigzagSlab.pentagonal_collar_join]),
    (``TubeSlab.ZigzagSlab.pentagonal_collar_vertex_join,
      [``TubeSlab.ZigzagSlab.pentagonal_collar_join]),
    (``TubeSlab.ZigzagSlab.pentagonal_collar_not_injective,
      [``TubeSlab.ZigzagSlab.pentagonal_collar_vertex_join]),
    (``TubeSlab.ZigzagSlab.pentagonal_collar_colours,
      [``TubeSlab.ZigzagSlab.pentagonal_collar_join,
       ``RotationSystem.edgeOf_injOn_dartsAt]),
    (``TubeSlab.ZigzagSlab.short_collarMiddle_outside,
      [``TubeSlab.ZigzagSlab.short_collarMiddle_ne_output]),
    (``TubeSlab.ZigzagSlab.short_collarInput_vertex_injective,
      [``TubeSlab.ZigzagSlab.short_collarMiddle_ne_output]),
    (``TubeSlab.ZigzagSlab.short_collarMiddle_vertex_injective,
      [``TubeSlab.ZigzagSlab.short_collarMiddle_ne_output,
       ``TubeSlab.ZigzagSlab.pentagonal_collar_join]),
    (``TubeSlab.ZigzagSlab.short_collar_mixed_iff,
      [``TubeSlab.ZigzagSlab.pentagonal_collar_join,
       ``TubeSlab.ZigzagSlab.pentagonal_collar_vertex_join]),
    (``TubeSlab.ZigzagSlab.collarVertex_eq_iff_identified,
      [``TubeSlab.ZigzagSlab.short_collarInput_vertex_injective,
       ``TubeSlab.ZigzagSlab.short_collarMiddle_vertex_injective,
       ``TubeSlab.ZigzagSlab.short_collar_mixed_iff]),
    (``TubeSlab.ZigzagSlab.short_collarVertex_outside,
      [``TubeSlab.ZigzagSlab.short_collarMiddle_outside]),
    (``ThreeStepCutRow.Cut.collar_vertex_geometry,
      [``TubeSlab.ZigzagSlab.short_collarVertex_outside,
       ``TubeSlab.ZigzagSlab.collarVertex_eq_iff_identified]),
    (``TubeSlab.ZigzagSlab.collar_previous_edge,
      [``TubeSlab.ZigzagSlab.six_second_edge,
       ``TubeSlab.ZigzagSlab.pentagonal_collar_join]),
    (``TubeSlab.ZigzagSlab.collarOutput_mate_region_iff,
      [``TubeSlab.ZigzagSlab.collar_previous_edge,
       ``TubeSlab.ZigzagSlab.short_collar_mixed_iff]),
    (``TubeSlab.ZigzagSlab.collar_input_complete,
      [``TubeSlab.ZigzagSlab.collarOutput_mate_not_old]),
    (``TubeSlab.ZigzagSlab.collar_boundary_complete,
      [``TubeSlab.ZigzagSlab.collarOutput_mate_region_iff,
       ``TubeSlab.ZigzagSlab.collarRegion_fresh]),
    (``TubeSlab.ZigzagSlab.collarInEquiv,
      [``TubeSlab.ZigzagSlab.collar_input_complete]),
    (``TubeSlab.ZigzagSlab.collarOutEquiv,
      [``TubeSlab.ZigzagSlab.collar_boundary_complete]),
    (``TubeSlab.ZigzagSlab.collarChord_irreflexive,
      [``RotationSystem.alpha_fixfree]),
    (``TubeSlab.ZigzagSlab.collarChord_functional,
      [``TubeSlab.ZigzagSlab.collarOutput_injective]),
    (``TubeSlab.ZigzagSlab.collarChord_colours,
      [``RotationSystem.edge_alpha]),
    (``ThreeStepCutRow.Cut.collar_port_geometry,
      [``ThreeStepCutRow.Cut.row_rotation,
       ``TubeSlab.ZigzagSlab.collar_input_complete,
       ``TubeSlab.ZigzagSlab.collar_boundary_complete]),
    (``ThreeStepCutRow.Cut.reduction_or_pentagonal_join,
      [``ThreeStepCutRow.Cut.row_rotation, ``ThreeStepCutRow.Cut.reduction,
       ``ThreeStepCutRow.Cut.reconstruct,
       ``ThreeStepCutRow.Cut.collar_vertex_geometry,
       ``TubeSlab.ZigzagSlab.pentagonal_collar_not_injective])]
  let forbidden : List Name := [
    `FourColor, `MettapediaFourColor, `Lean.ofReduceBool,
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
  logInfo m!"Pentagonal stop: {roots.length} roots; \
    {inspected.toList.length} declarations in the combined dependency closure; \
    complete Four Colour and finite tube stabilization absent."
