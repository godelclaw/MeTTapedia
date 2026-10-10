import Mettapedia.GraphTheory.FourColor.RefinedBeltTerminalPorts
import Lean.Util.CollectAxioms

/-! Audit original terminal port correspondence. This proves geometry and
ordering; a common complete terminal colouring remains a separate claim. -/

open Lean Elab Command
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let roots : List (Name × List Name) := [
    (``RefinedBeltTerminalPorts.tube_trace_terminal,
      [``ZigzagRing.ring_trace, ``ZigzagRing.tube_succ]),
    (``RefinedBeltTerminalPorts.source_output,
      [``ZigzagRing.CorridorTrace.crossing, ``ZigzagRing.CorridorTrace.matched,
       ``TubeSlab.SlabOf.alpha_interior]),
    (``RefinedBeltTerminalPorts.aligned_output,
      [``RefinedBeltTerminalPorts.tube_trace_terminal,
       ``RefinedBeltTerminalPorts.source_output]),
    (``RefinedBeltTerminalPorts.last_row_mate,
      [``TriangularRefinement.flip_boundary, ``RefinedIcosahedralBelt.rowB,
       ``RefinedIcosahedralBelt.outSide]),
    (``RefinedBeltTerminalPorts.complete_outside_port,
      [``RefinedBeltTerminalPorts.aligned_output,
       ``RefinedIcosahedralContinuation.cursor_row,
       ``RefinedBeltTerminalPorts.last_row_mate]),
    (``RefinedBeltTerminalPorts.supplied_complete_ports,
      [``RefinedIcosahedralContinuation.literal_belt,
       ``RefinedBeltTerminalPorts.complete_outside_port,
       ``RefinedIcosahedralRow.order_dart])]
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
  logInfo m!"Original refined belt terminal ports: {roots.length} roots; \
    {inspected.toList.length} declarations; no complete Four Colour theorem."
