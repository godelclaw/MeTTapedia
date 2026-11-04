import MettapediaFourColor.SphericalParityRoutes
import MettapediaFourColor.TriangularRefinementSharedEndCorridors
import MettapediaFourColor.NativeRefinementSphere
import MettapediaFourColor.SelectedFaceCharts
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.MinimumParityEdges.minimum_exists,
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
    ``FourColor.SelectedFaceCharts.supplied_roots]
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
  logInfo m!"Native parity routes: {roots.length} roots; {all.toList.length} declarations."
