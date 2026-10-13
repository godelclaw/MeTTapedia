import Mettapedia.GraphTheory.FourColor.L0DefectMonotoneTrap
import Lean.Util.CollectAxioms

/-! Audit the invariant excluding all defect-monotone component histories,
and the unrestricted history from the very same supplied path field.
No universal L0 refutation or kernel proof of fullerene admissibility is
claimed. The source replay checks the complete endpoint rotations. -/

open Lean Elab Command Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let roots : List (Name × List Name) := [
    (``L0DefectMonotoneTrap.incidence_data, []),
    (``L0DefectMonotoneTrap.assignment_proper, []),
    (``L0DefectMonotoneTrap.input_extends_path,
      [``FullereneL0ColourContract.OldExtension]),
    (``L0DefectMonotoneTrap.base_trapped, []),
    (``L0DefectMonotoneTrap.trapped_switch,
      [``SimpleGraph.Coloring.swap_apply_of_chain]),
    (``L0DefectMonotoneTrap.trapped_switch_of_total,
      [``SimpleGraph.Coloring.swap_apply_of_chain]),
    (``L0DefectMonotoneTrap.trapped_no_rim,
      [``FullereneL0ColourContract.extension_seed]),
    (``L0DefectMonotoneTrap.no_monotone_history_repair,
      [``L0DefectMonotoneTrap.trapped_switch,
       ``L0DefectMonotoneTrap.trapped_no_rim]),
    (``L0DefectMonotoneTrap.no_total_nonincreasing_history_repair,
      [``L0DefectMonotoneTrap.trapped_switch_of_total,
       ``L0DefectMonotoneTrap.trapped_no_rim]),
    (``L0DefectMonotoneTrap.trapped_scores, []),
    (``L0DefectMonotoneTrap.first_is_actual,
      [``SimpleGraph.Coloring.swap_apply_of_chain]),
    (``L0DefectMonotoneTrap.second_is_actual,
      [``SimpleGraph.Coloring.swap_apply_of_chain]),
    (``L0DefectMonotoneTrap.unrestricted_history,
      [``L0DefectMonotoneTrap.first_is_actual,
       ``L0DefectMonotoneTrap.second_is_actual]),
    (``L0DefectMonotoneTrap.unrestricted_rim,
      [``FullereneL0ColourContract.NewExtension]),
    (``L0DefectMonotoneTrap.unrestricted_costs, [])]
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
        throwError m!"Missing physical dependency in {root}: {name}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
  logInfo m!"L0 defect-monotone trap: {roots.length} roots; {all.toList.length} declarations; \
    complete current chains, arbitrary-length invariant, literal path and rim witnesses, \
    and unrestricted physical history. Standard axioms only; global L0 remains open."
