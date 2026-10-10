import Mettapedia.GraphTheory.FourColor.BranchedWireReplacementObstruction
import Lean.Util.CollectAxioms

/-! Audit the universal fixed-boundary wire obstruction. Physical exterior
repair and geometric coverage are separate obligations. -/

open Lean Elab Command
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let roots : List (Name × List Name) := [
    (``BranchedWireReplacementObstruction.forbidden_pair_seed, []),
    (``BranchedWireReplacementObstruction.forbidden_pair_no_extension,
      [``FullereneB00ColourContract.extension_seed]),
    (``BranchedWireReplacementObstruction.allowed_matching, []),
    (``BranchedWireReplacementObstruction.alternating_seed, []),
    (``BranchedWireReplacementObstruction.first_no_extension,
      [``FullereneB00ColourContract.extension_seed]),
    (``BranchedWireReplacementObstruction.second_no_extension,
      [``FullereneB00ColourContract.extension_seed]),
    (``BranchedWireReplacementObstruction.every_matching_has_failed_word,
      [``BranchedWireReplacementObstruction.allowed_matching,
       ``BranchedWireReplacementObstruction.forbidden_pair_no_extension,
       ``BranchedWireReplacementObstruction.first_no_extension,
       ``BranchedWireReplacementObstruction.second_no_extension]),
    (``BranchedWireReplacementObstruction.no_universal_fixed_port_repair,
      [``BranchedWireReplacementObstruction.every_matching_has_failed_word])]
  let forbidden : List Name := [
    `sorryAx, `Lean.ofReduceBool, `FourColor, `MettapediaFourColor,
    `Mettapedia.GraphTheory.FourColor.RefinedTerminalPalette,
    `Mettapedia.GraphTheory.FourColor.GoertzelV24FiveTubeExclusion,
    `Mettapedia.GraphTheory.FourColor.ZigzagRing.five_tube_normalize,
    `Mettapedia.GraphTheory.FourColor.ZigzagRing.tube_support_eq,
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
  logInfo m!"Branched wire obstruction: {roots.length} roots; \
    {inspected.toList.length} declarations; no complete Four Colour theorem."
