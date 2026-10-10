import Mettapedia.GraphTheory.FourColor.RefinedCapTerminalReduction
import Lean.Util.CollectAxioms

/-! Audit the original joint cap choices, actual native terminal sewing,
and reconstruction through the same retained exterior. Global source
geometry and branched class closure remain separate obligations. -/

open Lean Elab Command
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let roots : List (Name × List Name) := [
    (``RefinedCapTerminalWords.choose_first,
      [``RefinedCapColouring.colours_nonRed, ``RefinedCapColouring.colours_toggle]),
    (``RefinedCapTerminalWords.north_word,
      [``RefinedCapExteriorColouring.actual_left_word,
       ``RefinedCapTerminalWords.north_first, ``RefinedCapTerminalWords.north_second]),
    (``RefinedCapTerminalWords.south_word,
      [``RefinedCapExteriorColouring.actual_right_word,
       ``RefinedCapTerminalWords.south_first, ``RefinedCapTerminalWords.south_second]),
    (``RefinedCapTerminalTransfer.exchange,
      [``TwoExceptionalPortRow.exchange, ``RefinedCapTerminalTransfer.word_spikes]),
    (``RefinedCapTerminalTransfer.exchange_back,
      [``RefinedCapTerminalTransfer.exchange]),
    (``RefinedCapTerminalTransfer.exchange_history,
      [``RefinedCapTerminalTransfer.exchange,
       ``RefinedCapTerminalTransfer.exchange_back,
       ``GoertzelV24CorridorPumping.ExactRelationalTransfer.comp]),
    (``RefinedCapTerminalTransfer.diagonal_history,
      [``TwoExceptionalPortRow.two_colour_diagonal]),
    (``RefinedCapTerminalTransfer.compatible_words,
      [``RefinedCapTerminalWords.choose_first,
       ``RefinedCapTerminalWords.north_word, ``RefinedCapTerminalWords.south_word,
       ``RefinedCapColouring.colours_parity,
       ``RefinedCapTerminalTransfer.exchange_history,
       ``RefinedCapTerminalTransfer.diagonal_history,
       ``ZigzagRing.phasedTube_accepts, ``ZigzagRing.tube_accepts_iff]),
    (``RefinedCapTerminalColouring.exteriorColour_isColor,
      [``RefinedCapTerminalColouring.exteriorColour]),
    (``RefinedCapTerminalColouring.native_terminal,
      [``RefinedCapTerminalTransfer.compatible_words,
       ``RefinedCapExteriorColouring.actualExterior,
       ``RefinedCapTerminalColouring.exteriorColour_isColor,
       ``OpenTangleClosedWitness.glue]),
    (``RefinedCapTerminalColouring.terminal_colourable,
      [``RefinedCapTerminalColouring.native_terminal]),
    (``RefinedCapTerminalColouring.terminal_of_height,
      [``RefinedCapTerminalColouring.terminal_colourable]),
    (``RefinedCapTerminalColouring.supplied_terminal,
      [``RefinedIcosahedralContinuation.literal_belt,
       ``RefinedCapTerminalColouring.terminal_colourable]),
    (``RefinedCapTerminalReduction.closed_reduction,
      [``RefinedIcosahedralContinuation.repeated_reconstruction,
       ``RefinedCapTerminalColouring.terminal_of_height]),
    (``RefinedCapTerminalReduction.stopped_descent,
      [``RefinedCapTerminalReduction.closed_reduction]),
    (``RefinedCapTerminalReduction.native_two_steps,
      [``RefinedIcosahedralContinuation.every_final_input,
       ``RefinedCapTerminalColouring.terminal_of_height])]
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
  logInfo m!"Actual refined native terminal: {roots.length} roots; \
    {inspected.toList.length} declarations; no complete Four Colour theorem."
