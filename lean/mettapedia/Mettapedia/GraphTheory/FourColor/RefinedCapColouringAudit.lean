import Mettapedia.GraphTheory.FourColor.RefinedCapColouring
import Lean.Util.CollectAxioms

/-! Audit the uniform joint colouring of the original open refined cap.
Joining two caps to the actual shortened map is a separate obligation. -/

open Lean Elab Command
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let roots : List (Name × List Name) := [
    (``RefinedCapLayerColouring.radial_readback,
      [``RefinedCapLayerColouring.cycle, ``RefinedCapLayerColouring.frame]),
    (``RefinedCapLayerColouring.star,
      [``RefinedCapLayerColouring.radial_readback]),
    (``RefinedCapColouring.colours_nonRed, [``RefinedCapColouring.colours]),
    (``RefinedCapColouring.colours_toggle, [``RefinedCapColouring.colours]),
    (``RefinedCapColouring.colours_parity, [``RefinedCapColouring.colours]),
    (``RefinedCapColouring.outward_up, [``RefinedCapColouring.colours]),
    (``RefinedCapColouring.outward_down, [``RefinedCapColouring.colours]),
    (``RefinedCapColouring.colour_nonzero, [``RefinedCapColouring.raw_star]),
    (``RefinedCapColouring.colour_proper, [``RefinedCapColouring.raw_star]),
    (``RefinedCapColouring.internal_mate,
      [``TriangularRefinement.flip, ``TriangularRefinement.flip_involutive,
       ``RefinedCapShellGeometry.up_to_down, ``RefinedCapShellGeometry.down_to_up,
       ``RefinedCapShellGeometry.panel_wrap, ``RefinedCapShellGeometry.radial_out,
       ``RefinedCapColouring.cyclic_up_down, ``RefinedCapColouring.cyclic_down_up,
       ``RefinedCapColouring.cyclic_panel_wrap, ``RefinedCapColouring.radial_join]),
    (``RefinedCapColouring.original_boundary,
      [``RefinedCapShellGeometry.outer_port, ``RefinedCapColouring.boundary_readback])]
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
  logInfo m!"Original refined cap colouring: {roots.length} roots; \
    {inspected.toList.length} declarations; no complete Four Colour theorem."
