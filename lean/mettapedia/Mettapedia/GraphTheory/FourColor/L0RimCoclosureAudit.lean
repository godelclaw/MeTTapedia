import Mettapedia.GraphTheory.FourColor.L0RimCoclosure
import Lean.Util.CollectAxioms

/-! Dependency audit for the two rim pattern laws and their physical
spherical-shore consumer with compatible colouring reconstruction. -/

open Lean Elab Command Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let roots : List (Name × List Name) := [
    (``L0RimCoclosure.full_matching_exhaustive, []),
    (``L0RimCoclosure.plan_correct, [``FullereneL0ColourContract.NewExtension]),
    (``L0RimCoclosure.pattern_not_old, [``FullereneL0ColourContract.OldExtension]),
    (``L0RimCoclosure.physical_pattern_repair,
      [``L0RimCoclosure.full_matching_exhaustive, ``L0RimCoclosure.plan_correct,
       ``GoertzelV24PhysicalKempeNoncrossingClosure.orderedPhysicalMate_isActiveMatching,
       ``PortTangleKempeHistory.boundarySwitch_history,
       ``PortTangleKempeHistory.boundarySwitch_word]),
    (``L0RimCoclosure.physical_ready_repair,
      [``L0RimCoclosure.physical_pattern_repair]),
    (``L0RimCoclosure.literal_rim, [``FullereneL0ColourContract.new_proper_iff]),
    (``L0RimCoclosure.prefix_ready_repair,
      [``L0RimCoclosure.physical_ready_repair, ``L0RimCoclosure.literal_rim,
       ``PortTangleKempeHistory.History.trans]),
    (``L0RimCoclosure.class_ready_iff_rim,
      [``L0RimCoclosure.prefix_ready_repair,
       ``FullereneL0ColourContract.extension_of_new_col]),
    (``L0RimCoclosure.spherical_shore_repair,
      [``L0RimCoclosure.prefix_ready_repair,
       ``GoertzelV24PhysicalKempeNoncrossingClosure.orderedPhysicalMate_isNoncrossing])]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let forbidden : List Name := [
    `sorryAx, `Lean.ofReduceBool, `FourColor, `MettapediaFourColor,
    `Mettapedia.GraphTheory.Basic,
    `Mettapedia.GraphTheory.FourColor.SourceReconstructionClassical,
    `Mettapedia.GraphTheory.FourColor.L0SignedCountObstruction]
  let mut all : NameSet := {}
  for (root, required) in roots do
    let mut seen : NameSet := {}
    let mut todo := [root]
    while !todo.isEmpty do
      let name := todo.head!
      todo := todo.tail!
      if !seen.contains name then
        seen := seen.insert name
        all := all.insert name
        if forbidden.any (·.isPrefixOf name) then
          throwError m!"Forbidden dependency in {root}: {name}"
        if let some info := env.find? name then
          todo := info.getUsedConstantsAsSet.toList ++ todo
    for name in required do
      unless seen.contains name do
        throwError m!"Missing physical interpretation dependency in {root}: {name}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
  logInfo m!"L0 rim: {roots.length} roots; {all.toList.length} declarations; \
    current physical mates, spherical noncrossing, shared intermediate fields and literal rim colours. \
    No complete Four Colour theorem, catalogue certificate or global ready-state selection."
