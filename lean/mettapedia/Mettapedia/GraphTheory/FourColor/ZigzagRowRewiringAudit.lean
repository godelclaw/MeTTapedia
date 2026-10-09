import Mettapedia.GraphTheory.FourColor.ZigzagRowRewiring
import Lean.Util.CollectAxioms

/-! Dependency audit for exact one-port lifting and its actual-shore
interpretation. Universal exterior repair is not asserted. -/

open Lean Elab Command
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let roots : List (Name × List Name) := [
    (``ZigzagRing.reverseShift_matching, []),
    (``ZigzagRing.reverse_step_iff_cursor, [``ZigzagRing.accepts_iff]),
    (``ZigzagRing.reverse_step_iff, [``ZigzagRing.reverse_step_iff_cursor]),
    (``ZigzagRing.doubled_three_colours_obstruction, [``ZigzagRing.reverse_step_iff]),
    (``TubeSlab.ZigzagSlab.rewiringInput_nonzero, []),
    (``TubeSlab.ZigzagSlab.reverse_reconstruction_iff,
      [``ZigzagRing.reverse_step_iff, ``TubeSlab.ZigzagSlab.glueSideColoring,
       ``TubeSlab.ZigzagSlab.ringColoring_isTait]),
    (``TubeSlab.ZigzagSlab.repair_required,
      [``TubeSlab.ZigzagSlab.reverse_reconstruction_iff])]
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
  logInfo m!"One-port lifting: {roots.length} roots; \
    {inspected.toList.length} declarations in the combined dependency closure; \
    complete Four Colour and finite tube stabilization absent."
