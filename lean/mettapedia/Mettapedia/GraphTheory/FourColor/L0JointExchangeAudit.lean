import Mettapedia.GraphTheory.FourColor.L0HexagonComponentSupply
import Mettapedia.GraphTheory.FourColor.FacialSixPortPlanarity
import Lean.Util.CollectAxioms

/-! Dependency audit of the uniform boundary obstruction, the joint
hexagon matching lemma, whole-exterior component shortening and the literal
three-component repair. -/

open Lean Elab Command Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let roots : List (Name × List Name) := [
    (``L0BoundaryMotionObstruction.locked_extends_path, []),
    (``L0BoundaryMotionObstruction.no_ready_phase,
      [``L0BoundaryMotionObstruction.locked_matching_exhaustive]),
    (``L0BoundaryMotionObstruction.region_ports_mate_closed,
      [``GoertzelV24PortTanglePhysicalKempeClosure.physicalMate_eq_iff_of_active]),
    (``L0BoundaryMotionObstruction.no_ready_region,
      [``L0BoundaryMotionObstruction.no_ready_phase,
       ``L0BoundaryMotionObstruction.region_ports_mate_closed]),
    (``L0BoundaryMotionObstruction.InteriorHistory.physical, []),
    (``L0BoundaryMotionObstruction.InteriorHistory.word_eq, []),
    (``L0BoundaryMotionObstruction.interior_preparation_cannot_finish,
      [``L0BoundaryMotionObstruction.no_ready_region,
       ``L0BoundaryMotionObstruction.InteriorHistory.word_eq]),
    (``HexagonExcursionExchange.outside_matching_forced,
      [``L0RimCoclosure.full_matching_exhaustive]),
    (``HexagonExcursionExchange.rejoined_reachable_iff,
      [``HexagonExcursionExchange.outside_matching_forced]),
    (``HexagonExcursionExchange.incomplete_outside_observation, []),
    (``SixPortComponentExchange.terminal_reachable_iff, []),
    (``SixPortComponentExchange.matching_forced,
      [``HexagonExcursionExchange.outside_matching_forced,
       ``SixPortComponentExchange.terminal_reachable_iff]),
    (``SixPortComponentExchange.after_reachable_iff,
      [``SixPortComponentExchange.matching_forced]),
    (``SixPortComponentExchange.component_strictly_shrinks,
      [``SixPortComponentExchange.after_reachable_iff]),
    (``SixPortComponentExchange.component_size_decreases,
      [``SixPortComponentExchange.component_strictly_shrinks,
       ``Set.ncard_lt_ncard]),
    (``FacialSixPortPlanarity.off_face_dart, []),
    (``FacialSixPortPlanarity.alternating_connections_impossible,
      [``Mettapedia.GraphTheory.Embedding.exists_exactFaceCut_of_closedTrail,
       ``FacialSixPortPlanarity.off_face_dart]),
    (``FacialSixPortPlanarity.outside_matching_noncrossing,
      [``FacialSixPortPlanarity.alternating_connections_impossible]),
    (``FacialSixPortPlanarity.embedded_component_strictly_shrinks,
      [``FacialSixPortPlanarity.outside_matching_noncrossing,
       ``SixPortComponentExchange.component_strictly_shrinks]),
    (``L0HexagonComponentSupply.outside_matching, []),
    (``L0HexagonComponentSupply.old_graph, []),
    (``L0HexagonComponentSupply.new_graph, []),
    (``L0HexagonComponentSupply.actual_closed_component_shrinks,
      [``SixPortComponentExchange.component_strictly_shrinks,
       ``L0HexagonComponentSupply.outside_matching,
       ``L0HexagonComponentSupply.old_graph,
       ``L0HexagonComponentSupply.new_graph]),
    (``L0HexagonComponentSupply.actual_closed_component_size_decreases,
      [``L0HexagonComponentSupply.actual_closed_component_shrinks,
       ``Set.ncard_lt_ncard]),
    (``L0HexagonExchangeExample.initial_word, []),
    (``L0HexagonExchangeExample.initial_extends_path, []),
    (``L0HexagonExchangeExample.hex_preserves_boundary, []),
    (``L0HexagonExchangeExample.path_leaves_old_domain, []),
    (``L0HexagonExchangeExample.afterHex_is_actual,
      [``SimpleGraph.Coloring.swap_apply_of_chain]),
    (``L0HexagonExchangeExample.afterPath_is_actual,
      [``SimpleGraph.Coloring.swap_apply_of_chain]),
    (``L0HexagonExchangeExample.finished_is_actual,
      [``SimpleGraph.Coloring.swap_apply_of_chain]),
    (``L0HexagonExchangeExample.physical_history,
      [``L0HexagonExchangeExample.afterHex_is_actual,
       ``L0HexagonExchangeExample.afterPath_is_actual,
       ``L0HexagonExchangeExample.finished_is_actual]),
    (``L0HexagonExchangeExample.actual_component_sizes,
      [``L0HexagonExchangeExample.old_marked_members,
       ``L0HexagonExchangeExample.new_marked_members]),
    (``L0HexagonExchangeExample.literal_rim_reconstruction,
      [``L0RimCoclosure.literal_rim,
       ``L0HexagonExchangeExample.terminal_extension])]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let forbidden : List Name := [
    `sorryAx, `Lean.ofReduceBool, `FourColor, `MettapediaFourColor,
    `Mettapedia.GraphTheory.Basic,
    `Mettapedia.GraphTheory.FourColor.SourceReconstructionClassical,
    `Mettapedia.GraphTheory.FourColor.WheelRepairData,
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
        throwError m!"Missing load-bearing dependency in {root}: {name}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
  logInfo m!"L0 joint exchange: {roots.length} roots; {all.toList.length} declarations; \
    arbitrary interior preparation obstruction, geometric noncrossing, whole-exterior shortening \
    and literal three-component repair. \
    Universal exchange supply and unrestricted L0 selection remain open."
