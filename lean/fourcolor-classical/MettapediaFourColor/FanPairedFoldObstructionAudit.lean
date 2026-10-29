import MettapediaFourColor.FanPairedFoldObstruction
import Lean.Util.CollectAxioms

/-!
# Audit of the physical paired-fold obstruction

The failed immediate lift and the successful alternative retain one common
exterior. Native spherical geometry, strict dart descent, proper fields and
actual connected components are checked without original repair certificates.
-/

open Lean Elab Command FourColor FanPairedFoldObstruction

run_cmd do
  let env ← getEnv
  let contracts : List (Name × List Name) := [
    (``Smaller.cyclic, []), (``Smaller.triangular, []),
    (``Smaller.connected, []), (``Smaller.darts, []),
    (``Smaller.planar, []), (``Smaller.minimum_degree, []),
    (``Target.cyclic, []), (``Target.triangular, []),
    (``Target.connected, []), (``Target.darts, []),
    (``Target.planar, []), (``Target.minimum_degree, []),
    (``embed_injective, []), (``retained_vertices, []),
    (``smaller_edges, []), (``strict_darts, [``Smaller.darts,``Target.darts]),
    (``target_fan_degrees, []), (``smallerColouring, []),
    (``first, []), (``second, []), (``same_exterior_edges, []),
    (``inserted_ear, []), (``same_exterior, []),
    (``first_word, []), (``second_word, []), (``smaller_word, []),
    (``paired_component_exact, [``SimpleGraph.Coloring.kempe_component_iff_mem_chain]),
    (``second_is_actual_switch, [``SimpleGraph.Coloring.swap_apply_of_chain]),
    (``frame_obstructs, []),
    (``first_no_extension, [``frame_obstructs]),
    (``second_no_extension, [``frame_obstructs]),
    (``repair, []),
    (``repair_component_exact, [``SimpleGraph.Coloring.kempe_component_iff_mem_chain]),
    (``repair_is_actual_switch, [``SimpleGraph.Coloring.swap_apply_of_chain]),
    (``repair_history, [``repair_is_actual_switch]),
    (``repaired_extension, [``repair]), (``gap_before_after, [])]
  let forbidden := [`sorryAx,`Lean.ofReduceBool,`FourColor.Bulk,
    `FourColor.cfred,`FourColor.reducible_all,`FourColor.fourColorTheorem,
    `FourColor.ClassicalAssembly,`FourColor.CompositionalComplete,
    `FourColor.WheelComplete,`FourColor.SkeletonComplete,`FourColor.FanComplete,
    `FourColor.FanDegreeComplete,`FourColor.WheelRepairData,`FourColor.ExceptionalRepairData]
  let allowed := [``propext,``Classical.choice,``Quot.sound]
  let mut all : NameSet := {}
  for (root,required) in contracts do
    let mut todo := [root]
    let mut seen : NameSet := {}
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
        throwError m!"Missing physical or geometric dependency in {root}: {name}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Paired fold obstruction: {contracts.length} roots; \
    {all.toList.length} declarations; standard axioms; \
    zero original certificates or complete endpoints."
