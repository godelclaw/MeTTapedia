import MettapediaFourColor.HexagonalTransportCoordinates
import MettapediaFourColor.HexagonalParityTransport
import MettapediaFourColor.FanHoleBatchWitness
import MettapediaFourColor.RefinedIcosahedralLabels
import MettapediaFourColor.RefinedIcosahedralFanReduction
import Lean.Util.CollectAxioms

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
    ``FourColor.RefinedIcosahedralCorridors.complete_reconstruction]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.Bulk, `FourColor.Present, `FourColor.Configurations,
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
  logInfo m!"Native parity transport, whole witnesses and literal refinement readings: {roots.length} roots; {all.toList.length} declarations."
