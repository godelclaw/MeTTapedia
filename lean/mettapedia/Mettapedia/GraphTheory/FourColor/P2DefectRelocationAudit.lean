import Mettapedia.GraphTheory.FourColor.P2DefectRelocation
import Lean.Util.CollectAxioms

open Lean Meta Elab Command
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let roots : List (Name × List Name) := [
    (``P2DefectRelocation.initial_restriction, []),
    (``P2DefectRelocation.source_closed_readback,
      [``L0UnionConfinementObstruction.before_reads_exterior]),
    (``P2DefectRelocation.source_canonical, []),
    (``P2DefectRelocation.component0_membership,
      [``SimpleGraph.Coloring.kempe_component_iff_mem_chain]),
    (``P2DefectRelocation.component1_membership,
      [``SimpleGraph.Coloring.kempe_component_iff_mem_chain]),
    (``P2DefectRelocation.component2_membership,
      [``SimpleGraph.Coloring.kempe_component_iff_mem_chain]),
    (``P2DefectRelocation.transport_history,
      [``P2DefectRelocation.actual_step0, ``P2DefectRelocation.actual_step1,
       ``P2DefectRelocation.actual_step2]),
    (``P2DefectRelocation.routes_retained, []),
    (``P2DefectRelocation.common_edge_count, []),
    (``P2DefectRelocation.common_vertex_count, []),
    (``P2DefectRelocation.both_local_witnesses,
      [``P2DefectRelocation.old_rim, ``P2DefectRelocation.new_path]),
    (``P2DefectRelocation.shared_exterior, [``P2DefectRelocation.c3_apply]),
    (``P2DefectRelocation.targetField, []),
    (``P2DefectRelocation.target_edges_two, []),
    (``P2DefectRelocation.target_cubic, []),
    (``P2DefectRelocation.canonicalTargetField, [``P2DefectRelocation.targetField]),
    (``P2DefectRelocation.canonical_target, []),
    (``P2DefectRelocation.canonical_path, [``P2DefectRelocation.canonical_target]),
    (``P2DefectRelocation.target_old_rim_reading, []),
    (``P2DefectRelocation.target_path_reading, []),
    (``P2DefectRelocation.faithful_target_surgery,
      [``P2DefectRelocation.assembledVertex_bijective,
       ``P2DefectRelocation.common_edge_bijection,
       ``P2DefectRelocation.target_common_incidence,
       ``P2DefectRelocation.target_rim_incidence,
       ``P2DefectRelocation.target_path_incidence,
       ``P2DefectRelocation.shared_exterior]),
    (``P2DefectRelocation.actual_relocation,
      [``P2DefectRelocation.source_closed_readback,
       ``P2DefectRelocation.transport_history, ``P2DefectRelocation.old_rim,
       ``P2DefectRelocation.new_path, ``P2DefectRelocation.shared_exterior,
       ``P2DefectRelocation.canonical_target])]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let forbidden : List Name := [
    `sorryAx, `Lean.ofReduceBool, `FourColor, `MettapediaFourColor,
    `Mettapedia.GraphTheory.Basic,
    `Mettapedia.GraphTheory.FourColor.SourceReconstructionClassical,
    `Mettapedia.GraphTheory.FourColor.WheelRepairData,
    `Mettapedia.GraphTheory.FourColor.ExceptionalRepairData]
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
        throwError m!"Missing load-bearing dependency in {root}: {name}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
  logInfo m!"P2 defect relocation: {roots.length} roots; {all.toList.length} declarations; \
    standard axioms only. Three actual current components preserve one common \
    exterior and reconstruct the old rim and new path. The complete target \
    incidence field is proper and cubic, with a canonical target word. \
    Native geometry and marked-area decrease are program checks. No original \
    configuration certificate or complete Four Colour theorem is used; \
    uniform geometric supply and strict descent remain open."
