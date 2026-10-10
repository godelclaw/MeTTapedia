import Mettapedia.GraphTheory.FourColor.RefinedCapExteriorColouring
import Lean.Util.CollectAxioms

/-! Audit complete original belt coverage, two-cap exterior classification,
and genuine exterior colouring. The joint shortened-tube join remains open. -/

open Lean Elab Command
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let roots : List (Name × List Name) := [
    (``RefinedBeltExterior.cursor_entry,
      [``RefinedIcosahedralContinuation.cursor_row,
       ``RefinedIcosahedralBelt.row_rung, ``RefinedIcosahedralRow.cap_mate]),
    (``RefinedBeltExterior.rowA_image,
      [``RefinedBeltExterior.cursor_entry,
       ``RefinedBeltTerminalPorts.tube_trace_terminal]),
    (``RefinedBeltExterior.rowB_image,
      [``RefinedIcosahedralContinuation.cursor_row,
       ``RefinedBeltTerminalPorts.source_output]),
    (``RefinedBeltExterior.image_iff,
      [``RefinedBeltExterior.rowA_image, ``RefinedBeltExterior.rowB_image,
       ``RefinedIcosahedralBelt.rowVertex_injective,
       ``RefinedIcosahedralBelt.row_decode, ``ZigzagRing.tube_vertex_card]),
    (``RefinedBeltExterior.outsideKeep_iff, [``RefinedBeltExterior.image_iff]),
    (``RefinedBeltExterior.supplied_caps,
      [``RefinedIcosahedralContinuation.literal_belt,
       ``RefinedBeltExterior.outsideKeep_iff]),
    (``RefinedCapExteriorColouring.port_iff,
      [``RefinedCapColouring.IsPort, ``TriangularCellSubdivision.Boundary]),
    (``RefinedCapExteriorColouring.mate_layer, [``TriangularRefinement.flip]),
    (``RefinedCapExteriorColouring.south_flip,
      [``TriangularRefinement.flip, ``RefinedCapExteriorColouring.reflectSouth]),
    (``RefinedCapExteriorColouring.capColour_mate,
      [``RefinedCapColouring.internal_mate,
       ``RefinedCapExteriorColouring.mate_layer,
       ``RefinedCapExteriorColouring.south_flip]),
    (``RefinedCapExteriorColouring.originalCaps,
      [``RefinedCapExteriorColouring.capColour_mate,
       ``RefinedCapColouring.colour_nonzero, ``RefinedCapColouring.colour_proper]),
    (``RefinedCapExteriorColouring.actualExterior,
      [``RefinedBeltExterior.outsideKeep_iff,
       ``RefinedCapExteriorColouring.originalCaps]),
    (``RefinedCapExteriorColouring.actual_left_word,
      [``RefinedCapColouring.original_boundary, ``RefinedIcosahedralRow.order_dart]),
    (``RefinedCapExteriorColouring.actual_right_word,
      [``RefinedCapColouring.original_boundary,
       ``RefinedBeltTerminalPorts.complete_outside_port])]
  let forbidden : List Name := [
    `sorryAx, `Lean.ofReduceBool, `FourColor, `MettapediaFourColor,
    `Mettapedia.GraphTheory.FourColor.RefinedTerminalPalette,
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
  logInfo m!"Actual original two-cap exterior: {roots.length} roots; \
    {inspected.toList.length} declarations; no complete Four Colour theorem."
