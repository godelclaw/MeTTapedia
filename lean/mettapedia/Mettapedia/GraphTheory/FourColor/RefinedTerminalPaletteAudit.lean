import Mettapedia.GraphTheory.FourColor.RefinedTerminalPaletteObstruction
import Lean.Util.CollectAxioms

/-! Audit uniform refinement witnesses and the actual one-row joint-support
obstruction. Neither supplies a native phase-shortened or branched terminal. -/

open Lean Elab Command
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let roots : List (Name × List Name) := [
    (``TriangularRefinementColouring.fineColour_mate,
      [``TriangularRefinementColouring.sideCode_flip]),
    (``TriangularRefinementColouring.edgeColouring_isTait,
      [``GoertzelV24RotationDartColoring.edgeColoringOfDartColor_isTait]),
    (``TriangularRefinementColouring.boundary_readback,
      [``GoertzelV24RotationDartColoring.edgeColoringOfDartColor_edgeOf]),
    (``TriangularRefinementColouring.Icosahedral.native_source,
      [``TriangularRefinementColouring.edgeColouring_isTait,
       ``TriangularRefinementColouring.boundary_readback,
       ``TriangularRefinementColouring.Icosahedral.palette]),
    (``RefinedTerminalPaletteObstruction.plateau,
      [``ZigzagRing.Valid.cursor, ``ZigzagRing.accepts_iff]),
    (``RefinedTerminalPaletteObstruction.constant_of_one_row,
      [``RefinedTerminalPaletteObstruction.plateau]),
    (``RefinedTerminalPaletteObstruction.north_nonconstant,
      [``ZigzagRing.third_eq_add]),
    (``RefinedTerminalPaletteObstruction.every_coarse_north_no_one_row,
      [``RefinedTerminalPaletteObstruction.constant_of_one_row,
       ``RefinedTerminalPaletteObstruction.north_nonconstant]),
    (``RefinedTerminalPaletteObstruction.odd_terminal_policy,
      [``RefinedTerminalPaletteObstruction.every_coarse_north_no_one_row]),
    (``RefinedTerminalPaletteObstruction.source_north_no_one_row,
      [``TriangularRefinementColouring.boundary_readback,
       ``RefinedTerminalPaletteObstruction.every_coarse_north_no_one_row])]
  let forbidden : List Name := [
    `sorryAx, `Lean.ofReduceBool, `FourColor, `MettapediaFourColor,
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
        throwError m!"Forbidden finite stabilization or complete theorem in {root}: {name}"
    let axioms ← liftCoreM <| collectAxioms root
    for name in axioms do
      unless allowed.contains name do
        throwError m!"Unexpected axiom in {root}: {name}"
    logInfo m!"Audited {root}: {axioms.toList}"
  logInfo m!"Refined cap palettes: {roots.length} roots; \
    {inspected.toList.length} declarations in the combined dependency closure; \
    no complete Four Colour theorem or growing terminal table."
