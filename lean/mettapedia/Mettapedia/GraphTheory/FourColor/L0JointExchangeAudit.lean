import Mettapedia.GraphTheory.FourColor.L0HexagonComponentSupply
import Mettapedia.GraphTheory.FourColor.FacialSixPortPlanarity
import Mettapedia.GraphTheory.FourColor.FacialHexagonColourExchange
import Mettapedia.GraphTheory.FourColor.FacialHexagonExteriorExchange
import Mettapedia.GraphTheory.FourColor.L0BoundaryNormalization
import Mettapedia.GraphTheory.FourColor.L0ShoreCompletion
import Mettapedia.GraphTheory.FourColor.L0HexagonSupplierObstruction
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
    (``SixPortComponentExchange.outside_terminal_of_reachable, []),
    (``SixPortComponentExchange.after_reachable_implies_before, []),
    (``SixPortComponentExchange.subexterior_component_strictly_shrinks,
      [``SixPortComponentExchange.outside_terminal_of_reachable,
       ``SixPortComponentExchange.after_reachable_implies_before,
       ``SixPortComponentExchange.after_reachable_iff]),
    (``FacialSixPortPlanarity.off_face_dart, []),
    (``FacialSixPortPlanarity.alternating_connections_impossible,
      [``Mettapedia.GraphTheory.Embedding.exists_exactFaceCut_of_closedTrail,
       ``FacialSixPortPlanarity.off_face_dart]),
    (``FacialSixPortPlanarity.outside_matching_noncrossing,
      [``FacialSixPortPlanarity.alternating_connections_impossible]),
    (``FacialSixPortPlanarity.embedded_component_strictly_shrinks,
      [``FacialSixPortPlanarity.outside_matching_noncrossing,
       ``SixPortComponentExchange.component_strictly_shrinks]),
    (``DegreeOneBoundaryMatching.component_port_card,
      [``GoertzelV24FinitePathEndpointCount.card_degreeOneVertices_eq_two]),
    (``DegreeOneBoundaryMatching.existsUnique_other,
      [``DegreeOneBoundaryMatching.component_port_card]),
    (``DegreeOneBoundaryMatching.mate_involutive,
      [``DegreeOneBoundaryMatching.existsUnique_other]),
    (``DegreeOneBoundaryMatching.reachable_iff,
      [``DegreeOneBoundaryMatching.existsUnique_other]),
    (``CubicTwoColourGraph.degree_two,
      [``CubicTwoColourGraph.incidentColour_injective]),
    (``TwoRegularMatchingCut.cut_degrees,
      [``TwoRegularMatchingCut.degree_at_port,``TwoRegularMatchingCut.degree_off_ports]),
    (``TwoRegularMatchingCut.cut_endpoints,
      [``TwoRegularMatchingCut.degree_at_port,``TwoRegularMatchingCut.degree_off_ports]),
    (``FacialHexagonColourExchange.matching_exists,
      [``DegreeOneBoundaryMatching.reachable_iff,
       ``TwoRegularMatchingCut.cut_degrees,``CubicTwoColourGraph.degree_two]),
    (``FacialHexagonColourExchange.exists_actual_hex_flip,
      [``SimpleGraph.Coloring.swap_apply_of_chain,
       ``FacialHexagonColourExchange.hexChain_saturated]),
    (``FacialHexagonColourExchange.graph_after, []),
    (``FacialHexagonColourExchange.physical_exchange,
      [``FacialHexagonColourExchange.matching_exists,
       ``FacialHexagonColourExchange.exists_actual_hex_flip,
       ``FacialHexagonColourExchange.graph_after,
       ``FacialHexagonColourExchange.restore_before,
       ``FacialSixPortPlanarity.embedded_component_strictly_shrinks]),
    (``FacialHexagonExteriorExchange.keep_splice, []),
    (``FacialHexagonExteriorExchange.exterior_flip,
      [``SimpleGraph.Coloring.swap_apply_of_chain]),
    (``FacialHexagonExteriorExchange.boundary_fixed, []),
    (``FacialHexagonExteriorExchange.exterior_exchange,
      [``FacialHexagonColourExchange.matching_exists,
       ``FacialHexagonExteriorExchange.exterior_flip,
       ``FacialHexagonExteriorExchange.boundary_fixed,
       ``FacialHexagonExteriorExchange.keep_splice,
       ``SixPortComponentExchange.subexterior_component_strictly_shrinks]),
    (``FacialHexagonExteriorExchange.exists_geometric_minimum, []),
    (``FacialHexagonExteriorExchange.exists_hexagon_reduced_field,
      [``FacialHexagonExteriorExchange.exists_geometric_minimum,
       ``FacialHexagonExteriorExchange.exterior_exchange]),
    (``L0BoundaryNormalization.locked_old_extension, []),
    (``L0BoundaryNormalization.reflection_crossing, []),
    (``L0BoundaryNormalization.noncrossing_of_reflected_order,
      [``L0BoundaryNormalization.reflection_crossing]),
    (``L0BoundaryNormalization.code_map, []),
    (``L0BoundaryNormalization.boundary_progress,
      [``L0BoundaryNormalization.code_map]),
    (``L0BoundaryNormalization.physical_progress,
      [``L0BoundaryNormalization.boundary_progress,
       ``PortTangleKempeHistory.boundarySwitch_word,
       ``PortTangleKempeHistory.boundarySwitch_history]),
    (``L0BoundaryNormalization.physical_normalization,
      [``L0BoundaryNormalization.physical_progress,
       ``L0BoundaryNormalization.zero_rank,
       ``GoertzelV24PortTangleCutParity.sum_boundaryWord_eq_zero]),
    (``L0BoundaryNormalization.physical_rim_or_locked,
      [``L0BoundaryNormalization.physical_normalization,
       ``L0RimCoclosure.physical_ready_repair,
       ``L0RimCoclosure.literal_rim]),
    (``L0BoundaryNormalization.spherical_shore_rim_or_locked,
      [``L0BoundaryNormalization.physical_rim_or_locked,
       ``GoertzelV24PhysicalKempeNoncrossingClosure.orderedPhysicalMate_isNoncrossing]),
    (``VertexShoreKempeTransport.originalEdge_injective_at_vertex, []),
    (``VertexShoreKempeTransport.view_proper,
      [``VertexShoreKempeTransport.originalEdge_injective_at_vertex]),
    (``VertexShoreKempeTransport.source_colour_index, []),
    (``VertexShoreKempeTransport.component_region, []),
    (``VertexShoreKempeTransport.view_switch,
      [``VertexShoreKempeTransport.component_region]),
    (``VertexShoreKempeTransport.step_history,
      [``VertexShoreKempeTransport.view_switch]),
    (``VertexShoreKempeTransport.history,
      [``VertexShoreKempeTransport.step_history]),
    (``VertexShoreKempeTransport.word_fixed, []),
    (``VertexShoreKempeTransport.primal_graph_eq, []),
    (``VertexShoreKempeTransport.exists_reduced_shore_field,
      [``VertexShoreKempeTransport.history,
       ``VertexShoreKempeTransport.word_fixed,
       ``FacialHexagonExteriorExchange.exists_hexagon_reduced_field]),
    (``L0ShoreCompletion.complete,
      [``OpenTangleClosedWitness.glueOpen,
       ``OpenTangleVertexOccurrence.reassemble_colouring,
       ``VertexShoreKempeTransport.source_colour_index]),
    (``L0ShoreCompletion.native_guards,
      [``L0NativeShoreGeometry.connected_and_cyclic,
       ``OpenTangleIsomorphism.Iso.connected,
       ``OpenTangleVertexSideReturn.returnCode_eq,
       ``L0BoundaryNormalization.reflection_rotate]),
    (``L0ShoreCompletion.complete_locked,
      [``L0ShoreCompletion.complete,``L0BoundaryNormalization.locked_old_extension]),
    (``L0ShoreCompletion.locked_reduced,
      [``L0ShoreCompletion.complete_locked,
       ``VertexShoreKempeTransport.exists_reduced_shore_field,
       ``VertexShoreKempeTransport.primal_graph_eq]),
    (``L0ShoreCompletion.rim_or_reduced_locked,
      [``L0BoundaryNormalization.physical_rim_or_locked,
       ``L0BoundaryNormalization.noncrossing_of_reflected_order,
       ``L0ShoreCompletion.locked_reduced]),
    (``L0ShoreCompletion.native_rim_or_reduced_locked,
      [``L0ShoreCompletion.native_guards,``L0ShoreCompletion.rim_or_reduced_locked]),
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
       ``L0HexagonExchangeExample.terminal_extension]),
    (``L0HexagonSupplierObstruction.initial_locked, []),
    (``L0HexagonSupplierObstruction.initial_extends_path, []),
    (``L0HexagonSupplierObstruction.initial_transparent,
      [``SimpleGraph.Coloring.kempe_component_iff_mem_chain]),
    (``L0HexagonSupplierObstruction.no_boundary_avoiding_preparation,
      [``L0HexagonSupplierObstruction.initial_transparent,
       ``SimpleGraph.Coloring.IsTransparent.eq_of_reflTransGen]),
    (``L0HexagonSupplierObstruction.no_two_phases,
      [``SimpleGraph.KempePairHistory.pointwise,
       ``SimpleGraph.Coloring.changed_neighbour_of_pointwise_swap]),
    (``L0HexagonSupplierObstruction.after1_is_actual,
      [``SimpleGraph.Coloring.swap_apply_of_chain]),
    (``L0HexagonSupplierObstruction.after2_is_actual,
      [``SimpleGraph.Coloring.swap_apply_of_chain]),
    (``L0HexagonSupplierObstruction.after3_is_actual,
      [``SimpleGraph.Coloring.swap_apply_of_chain]),
    (``L0HexagonSupplierObstruction.physical_history,
      [``L0HexagonSupplierObstruction.after1_is_actual,
       ``L0HexagonSupplierObstruction.after2_is_actual,
       ``L0HexagonSupplierObstruction.after3_is_actual]),
    (``L0HexagonSupplierObstruction.literal_rim_reconstruction,
      [``L0RimCoclosure.literal_rim,
       ``L0HexagonSupplierObstruction.terminal_extension])]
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
    arbitrary interior preparation obstruction, geometric noncrossing, supplied matching, \
    actual full-source hexagon exchange, whole-exterior shortening \
    and literal three-component repair; cut-open exterior shortening, independently \
    supplied geometric minimum and physical normalization to one locked boundary pattern; \
    exact native witness completion, endpoint-supplied reversed cyclic order \
    and shared shore histories to the locked geometric normal form. \
    Universal exchange supply and unrestricted L0 selection remain open."
