import MettapediaFourColor.RefinedCylinderFanReduction
import MettapediaFourColor.RefinedIcosahedralFanReduction
import MettapediaFourColor.HexagonalTransportCoordinates
import Lean.Util.CollectAxioms

/-! Dependency audit of geometry, supply, joint reconstruction and actual consumers. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.HexagonalTransportCoordinates.rim_injective,
    ``FourColor.HexagonalTransportCoordinates.endpoints_at,
    ``FourColor.HexagonalTransportCoordinates.centre_injective,
    ``FourColor.HexagonalTransportCoordinates.centres_independent,
    ``FourColor.HexagonalTransportCoordinates.centre_bounds,
    ``FourColor.FanHoleBatch.parity_output_exists,
    ``FourColor.FanHoleBatch.ParityOutput.strict_darts,
    ``FourColor.FanHoleBatch.ParityOutput.eulerian,
    ``FourColor.FanHoleBatch.ParityOutput.reconstruct,
    ``FourColor.FanHoleBatch.ParityOutput.reconstruct_kept,
    ``FourColor.FanHoleBatch.ParityOutput.reconstruct_removed,
    ``FourColor.HexagonalParityTransport.balance,
    ``FourColor.HexagonalParityTransport.endpoint_parity,
    ``FourColor.HexagonalParityTransport.site_contribution,
    ``FourColor.HexagonalParityTransport.native_transport,
    ``FourColor.CubicDualGeometry.geometry,
    ``FourColor.CubicDualGeometry.degree_dart,
    ``FourColor.TriangularRefinementCoordinates.point_turn_flip,
    ``FourColor.TriangularRefinementCoordinates.local_boundary,
    ``FourColor.TriangularRefinementCoordinates.local_boundary_turn,
    ``FourColor.TriangularRefinementCoordinates.reading_phi,
    ``FourColor.TriangularRefinementCoordinates.equal_vertices_equal_readings,
    ``FourColor.RefinedIcosahedralLabels.labels,
    ``FourColor.RefinedIcosahedralLabels.corners_distinct,
    ``FourColor.RefinedIcosahedralLabels.geometry,
    ``FourColor.RefinedIcosahedralLabels.minimum_five,
    ``FourColor.RefinedIcosahedralLabels.down_degree,
    ``FourColor.TriangularRefinementCoordinates.boundary_neighbour_word,
    ``FourColor.TriangularRefinementCoordinates.boundary_neighbours_distinct,
    ``FourColor.TriangularRefinementCoordinates.potential_adjacent_bound,
    ``FourColor.TriangularRefinementCoordinates.corridor_centres_independent,
    ``FourColor.TriangularRefinementCoordinates.matched_centres_independent,
    ``FourColor.TriangularRefinementCoordinates.matched_centres_injective,
    ``FourColor.TriangularRefinementCoordinates.first_row_neighbours_distinct,
    ``FourColor.TriangularRefinementCoordinates.corridorSite,
    ``FourColor.TriangularRefinementCoordinates.corridor_endpoint_parity,
    ``FourColor.RefinedIcosahedralCorridors.matching,
    ``FourColor.RefinedIcosahedralCorridors.endpoints_cover,
    ``FourColor.RefinedIcosahedralCorridors.edge_corners_distinct,
    ``FourColor.RefinedIcosahedralCorridors.centres_injective,
    ``FourColor.RefinedIcosahedralCorridors.centres_independent,
    ``FourColor.RefinedIcosahedralCorridors.centres_degree_six,
    ``FourColor.RefinedIcosahedralCorridors.five_iff_endpoint,
    ``FourColor.RefinedIcosahedralCorridors.sites_independent,
    ``FourColor.RefinedIcosahedralCorridors.joint_parity,
    ``FourColor.RefinedIcosahedralCorridors.sites_cancel,
    ``FourColor.RefinedIcosahedralCorridors.eulerian_output,
    ``FourColor.RefinedIcosahedralCorridors.four_colourable,
    ``FourColor.RefinedIcosahedralCorridors.complete_reconstruction,
    ``FourColor.MinimumParityEdges.minimum_exists,
    ``FourColor.MinimumParityEdges.no_selected_triangle_pair,
    ``FourColor.MinimumParityEdges.graph_acyclic,
    ``FourColor.MinimumParityEdges.degree_five_one,
    ``FourColor.MinimumParityEdges.degree_six_zero_or_two,
    ``FourColor.SphericalParitySelection.supplied_forest,
    ``FourColor.DegreeTwoPathComponents.component_path,
    ``FourColor.DegreeTwoPathComponents.spanning_path_edges,
    ``FourColor.NativeCorridorFlanks.edge_choice,
    ``FourColor.NativePathChoices.choose,
    ``FourColor.SphericalParityRoutes.supplied_routes,
    ``FourColor.TriangularRefinementCoordinates.turning_centres_independent,
    ``FourColor.TriangularRefinementCoordinates.common_last_centres_independent,
    ``FourColor.TriangularRefinementCoordinates.common_first_centres_independent,
    ``FourColor.RefinementCurvatureFiveSix.fiveDarts_card_preserved,
    ``FourColor.RefinementFiveSixGeometry.geometry,
    ``FourColor.NativeTriangularCharts.chart,
    ``FourColor.NativeTriangularCharts.coarse,
    ``FourColor.NativeTriangularCharts.coarse_face_card,
    ``FourColor.NativeTriangularCharts.coarse_five_darts_sixty,
    ``FourColor.NativeTriangularCharts.coarse_connected,
    ``FourColor.NativeTriangularCharts.coarse_neighbours_distinct,
    ``FourColor.NativeTriangularCharts.refined_geometry,
    ``FourColor.NativeTriangularCharts.refined_corner_degree,
    ``FourColor.SelectedFaceCharts.same_face_selected_eq,
    ``FourColor.SelectedFaceCharts.supplied_roots,
    ``FourColor.SphericalParityRoutes.supplied_routes_no_triangle,
    ``FourColor.NativeRouteEdges.edge_injective,
    ``FourColor.NativeRouteEdges.all_charts,
    ``FourColor.NativeRouteEdges.covers_edge,
    ``FourColor.NativeRouteEdges.edge_count,
    ``FourColor.NativeTriangularCharts.originalVertex_injective,
    ``FourColor.NativeTriangularCharts.originalVertex_degree,
    ``FourColor.NativeTriangularCharts.five_iff_original,
    ``FourColor.NativeTriangularCharts.edge_corners_injective,
    ``FourColor.NativeTriangularCharts.separated_no_common_face,
    ``FourColor.NativeTriangularCharts.joined_corridors,
    ``FourColor.NativeRouteEdges.joined_choices,
    ``FourColor.NativeRouteEdges.endpoint_incidence,
    ``FourColor.NativeRouteEdges.route_centres_injective,
    ``FourColor.NativeRouteEdges.route_centres_independent,
    ``FourColor.NativeRouteFans.joint_parity,
    ``FourColor.NativeRouteFans.sites_cancel,
    ``FourColor.NativeRouteFans.sites_independent,
    ``FourColor.NativeRouteFans.nonempty_index,
    ``FourColor.NativeRouteFans.eulerian_output,
    ``FourColor.NativeRouteFans.complete_reconstruction,
    ``FourColor.SuppliedNativeFanReduction.complete_reconstruction,
    ``FourColor.SuppliedNativeFanReduction.four_colourable,
    ``FourColor.RefinedCylinderFanReduction.degrees,
    ``FourColor.RefinedCylinderFanReduction.complete_reconstruction,
    ``FourColor.RefinedCylinderFanReduction.vertices_lower_bound]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.Bulk, `FourColor.Present,
    `FourColor.Configurations,
    `FourColor.theConfig, `FourColor.theRedpart, `FourColor.Discharge,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.TriangleChainComplete,
    `FourColor.P2Replay62, `FourColor.WheelComplete,
    `FourColor.DiamondProfileData, `FourColor.WheelRepairData,
    `FourColor.ExceptionalRepairData, `FourColor.check_reducible_valid,
    `FourColor.check_reducible_valid_num, `FourColor.check_reducible_valid_at,
    `FourColor.Hypermap.MinimalCounterExample,
    `FourColor.MinimalExceptionalEmbedding]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut all : NameSet := {}
  for root in roots do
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
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Supplied native fans: {roots.length} roots; {all.toList.length} declarations."
