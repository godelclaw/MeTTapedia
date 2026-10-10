import Mettapedia.GraphTheory.FourColor.RefinedCapShellGeometry
import Mettapedia.GraphTheory.FourColor.TwoExceptionalPortRow
import Lean.Util.CollectAxioms

/-! Audit original fine-cap shell geometry and explicit joint row witnesses.
The uniform cap path and the phase-shortened terminal bridge remain separate.
-/

open Lean Elab Command
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let roots : List (Name × List Name) := [
    (``RefinedCapShellGeometry.shellEquiv,
      [``RefinedCapShellGeometry.encode_decode, ``RefinedCapShellGeometry.decode_encode]),
    (``RefinedCapShellGeometry.cap_vertex_card,
      [``RefinedCapShellGeometry.shellEquiv]),
    (``RefinedCapShellGeometry.up_to_down, [``TriangularRefinement.flip]),
    (``RefinedCapShellGeometry.down_to_up, [``TriangularRefinement.flip]),
    (``RefinedCapShellGeometry.panel_wrap, [``TriangularRefinement.flip_boundary]),
    (``RefinedCapShellGeometry.radial_out, [``TriangularRefinement.flip]),
    (``RefinedCapShellGeometry.outer_port, [``TriangularCellSubdivision.boundaryDart]),
    (``TwoExceptionalPortRow.two_colour_diagonal, [``ZigzagRing.accepts_iff]),
    (``TwoExceptionalPortRow.exchange,
      [``ZigzagRing.accepts_iff, ``TwoExceptionalPortRow.exchange_valid,
       ``TwoExceptionalPortRow.exchange_output]),
    (``TwoExceptionalPortRow.exchange_rotated, [``TwoExceptionalPortRow.exchange])]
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
        throwError m!"Forbidden dependency in {root}: {name}"
    let axioms ← liftCoreM <| collectAxioms root
    for name in axioms do
      unless allowed.contains name do
        throwError m!"Unexpected axiom in {root}: {name}"
    logInfo m!"Audited {root}: {axioms.toList}"
  logInfo m!"Refined cap shells and joint rows: {roots.length} roots; \
    {inspected.toList.length} declarations; no complete Four Colour theorem."
