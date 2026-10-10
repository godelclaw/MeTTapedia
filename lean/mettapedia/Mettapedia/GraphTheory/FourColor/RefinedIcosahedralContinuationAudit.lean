import Mettapedia.GraphTheory.FourColor.RefinedIcosahedralContinuation
import Lean.Util.CollectAxioms

/-! Audit independent belt depth, literal supply and repeated compatible
reconstruction. Global source geometry and native terminal colourability
remain separate obligations. -/

open Lean Elab Command
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let roots : List (Name × List Name) := [
    (``RefinedIcosahedralContinuation.advance_row,
      [``RefinedIcosahedralBelt.row_rung, ``RefinedIcosahedralRow.row_left]),
    (``RefinedIcosahedralContinuation.cursor_row,
      [``RefinedIcosahedralContinuation.advance_row,
       ``RefinedIcosahedralContinuation.cursor_first]),
    (``RefinedIcosahedralContinuation.hex_depth,
      [``RefinedIcosahedralContinuation.cursor_row,
       ``RefinedIcosahedralSeam.hexagonal_face]),
    (``RefinedIcosahedralContinuation.literal_belt,
      [``RefinedIcosahedralContinuation.hex_depth,
       ``ThreeStepCutRow.Cut.literal_tube_of_depth]),
    (``RefinedIcosahedralContinuation.repeated_reconstruction,
      [``RefinedIcosahedralContinuation.hex_depth,
       ``ThreeStepCutRow.Cut.literal_tube_of_depth,
       ``ZigzagRing.phaseClosed_class,
       ``ZigzagRing.phasedTube_reconstruct_many,
       ``OpenTangleClosedWitness.replace]),
    (``RefinedIcosahedralContinuation.two_reductions,
      [``RefinedIcosahedralContinuation.hex_depth,
       ``ThreeStepCutRow.Cut.two_reductions_of_depth]),
    (``RefinedIcosahedralContinuation.every_final_input,
      [``RefinedIcosahedralContinuation.hex_depth,
       ``TubeSlab.SlabOf.successive_reconstruct])]
  let forbidden : List Name := [
    `FourColor, `MettapediaFourColor,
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
        throwError m!"Finite stabilization or complete theorem in {root}: {name}"
    let axioms ← liftCoreM <| collectAxioms root
    for name in axioms do
      unless allowed.contains name do
        throwError m!"Unexpected axiom in {root}: {name}"
    logInfo m!"Audited {root}: {axioms.toList}"
  logInfo m!"Refined belt continuation: {roots.length} roots; \
    {inspected.toList.length} declarations in the combined dependency closure; \
    finite stabilization certificates and complete classical theorem absent."
