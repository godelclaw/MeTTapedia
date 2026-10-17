import Mettapedia.GraphTheory.FourColor.L0RootedExchangeForkObstruction
import Lean.Util.CollectAxioms

/-! Audit the literal rooted fork and its unrestricted initial fixed-pair
phase obstruction. Native rotation and marked-face checks are separately
replayed; these roots certify incidence-level fields and actual histories. -/
open Lean Elab Command
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let roots : List (Name × List Name) := [
    (``L0RootedExchangeForkObstruction.actual_switch,
      [``SimpleGraph.Coloring.swap_apply_of_chain]),
    (``L0RootedExchangeForkObstruction.roots_are_original_ports,[]),
    (``L0RootedExchangeForkObstruction.both_histories,
      [``L0RootedExchangeForkObstruction.actual_switch]),
    (``L0RootedExchangeForkObstruction.initial_path_witness,[]),
    (``L0RootedExchangeForkObstruction.all_path_witnesses,[]),
    (``L0RootedExchangeForkObstruction.no_ready_field,
      [``L0CanonicalObstruction.finishingTest_iff]),
    (``L0RootedExchangeForkObstruction.no_initial_pair_phase,
      [``SimpleGraph.KempePairHistory.pointwise,
       ``SimpleGraph.Coloring.changed_neighbour_of_pointwise_swap]),
    (``L0RootedExchangeForkObstruction.same_ports_different_fields,[]),
    (``L0RootedExchangeForkObstruction.different_edge_count,[]),
    (``L0RootedExchangeForkObstruction.actual_repair_switch,
      [``SimpleGraph.Coloring.swap_apply_of_chain]),
    (``L0RootedExchangeForkObstruction.alternative_repairs,
      [``L0RootedExchangeForkObstruction.actual_switch,
       ``L0RootedExchangeForkObstruction.actual_repair_switch,
       ``L0RootedExchangeForkObstruction.literal_alternative_rim])]
  let allowed : List Name := [``propext,``Classical.choice,``Quot.sound]
  let forbidden : List Name := [
    `sorryAx,`Lean.ofReduceBool,`FourColor,`MettapediaFourColor,
    `Mettapedia.GraphTheory.Basic,
    `Mettapedia.GraphTheory.FourColor.SourceReconstructionClassical,
    `Mettapedia.GraphTheory.FourColor.WheelRepairData,
    `Mettapedia.GraphTheory.FourColor.ExceptionalRepairData]
  let mut all : NameSet := {}
  for (root,required) in roots do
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
        throwError m!"Missing load-bearing dependency in {root}: {name}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
  logInfo m!"Rooted exchange fork: {roots.length} roots; {all.toList.length} declarations; \
    proper canonical path, arbitrary initial fixed-pair phases, four actual current-component \
    switches, both nonfinishing orders and distinct complete endpoints with equal port colours. \
    A different colour pair at the same full intermediate field supplies a literal rim. \
    Native geometry is separately program checked. Unrestricted L0 selection remains open."
