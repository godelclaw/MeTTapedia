import Mettapedia.GraphTheory.FourColor.L0FacialHistoryObstruction
import Lean.Util.CollectAxioms

/-! Dependency audit for the facial-history obstruction and its
unrestricted actual-component repair through a shared complete field. -/

open Lean Elab Command Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let roots : List (Name × List Name) := [
    (``L0FacialHistoryObstruction.initial_no_facial_component,
      [``SimpleGraph.Coloring.kempe_component_iff_mem_chain]),
    (``L0FacialHistoryObstruction.facial_step_from_initial,
      [``L0FacialHistoryObstruction.initial_no_facial_component]),
    (``L0FacialHistoryObstruction.facial_history_stays,
      [``L0FacialHistoryObstruction.facial_step_from_initial]),
    (``L0FacialHistoryObstruction.initial_extends_path, []),
    (``L0FacialHistoryObstruction.initial_not_ready,
      [``L0RimCoclosure.pattern_not_old]),
    (``L0FacialHistoryObstruction.no_facial_history_finishes,
      [``L0FacialHistoryObstruction.facial_history_stays,
       ``L0FacialHistoryObstruction.initial_not_ready]),
    (``L0FacialHistoryObstruction.first_is_actual,
      [``SimpleGraph.Coloring.swap_apply_of_chain]),
    (``L0FacialHistoryObstruction.second_is_actual,
      [``SimpleGraph.Coloring.swap_apply_of_chain]),
    (``L0FacialHistoryObstruction.unrestricted_history,
      [``L0FacialHistoryObstruction.first_is_actual,
       ``L0FacialHistoryObstruction.second_is_actual]),
    (``L0FacialHistoryObstruction.literal_rim_reconstruction,
      [``L0RimCoclosure.literal_rim,
       ``L0FacialHistoryObstruction.terminal_extension])]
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
        throwError m!"Missing physical history dependency in {root}: {name}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
  logInfo m!"L0 facial obstruction: {roots.length} roots; {all.toList.length} declarations; \
    all facial history lengths excluded, two actual unrestricted switches and literal rim reconstruction. \
    No unrestricted L0 refutation, complete Four Colour theorem or catalogue certificate."
