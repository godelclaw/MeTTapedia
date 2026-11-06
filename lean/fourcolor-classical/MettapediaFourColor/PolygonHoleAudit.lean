import MettapediaFourColor.CylinderPolygonReduction
import MettapediaFourColor.FiveCylinderReduction
import MettapediaFourColor.TriangleColourPropagation
import MettapediaFourColor.IcosahedralPolygonSupply
import MettapediaFourColor.CylinderAffinePolygonSupply
import MettapediaFourColor.RegionPolygonSelection
import MettapediaFourColor.DefectTreeSupply
import MettapediaFourColor.JunctionArmEdges
import MettapediaFourColor.TriangularStripPhaseObstruction
import MettapediaFourColor.DefectRegionGeometry
import MettapediaFourColor.ConnectedRegionObstruction
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.PermutationCycleTransfer.move_label_cyclic,
    ``FourColor.PermutationCycleTransfer.movedLabel_count,
    ``FourColor.TriangularFlip.chart_injective,
    ``FourColor.TriangularFlip.flipRotation_eq_face,
    ``FourColor.TriangularFlip.flipped_spherical,
    ``FourColor.TriangularFlip.degree_balance,
    ``FourColor.TriangularFlip.supplied_corners,
    ``FourColor.TriangularFlip.flipped_hub_degree,
    ``FourColor.TriangularFlip.outside_adjacent,
    ``FourColor.TriangularFlip.hub_rotation,
    ``FourColor.TriangularFlip.hub_target,
    ``FourColor.PolygonHole.program_exists,
    ``FourColor.PolygonHole.Program.exact_steps,
    ``FourColor.PolygonHole.Program.fill_spherical,
    ``FourColor.PolygonHole.Program.fill_darts,
    ``FourColor.PolygonHole.Program.fill_parity,
    ``FourColor.PolygonHole.Program.fill_preserved,
    ``FourColor.PolygonHole.Program.reconstruct,
    ``FourColor.PolygonHole.Program.fill_outside_simple,
    ``FourColor.PolygonHoleBatch.program_exists,
    ``FourColor.PolygonHoleBatch.Program.output,
    ``FourColor.PolygonHoleBatch.Output.strict_darts,
    ``FourColor.PolygonHoleBatch.Output.reconstruct_kept,
    ``FourColor.PolygonHoleBatch.Output.reconstruct_removed,
    ``FourColor.PolygonHoleBatch.Output.four_colourable,
    ``FourColor.HexagonTriangleFilling.contribution_indicator,
    ``FourColor.HexagonTriangleBatch.program_exists,
    ``FourColor.CylinderPolygonReduction.supplied_program,
    ``FourColor.CylinderPolygonReduction.exact_reduction,
    ``FourColor.CylinderPolygonReduction.unbounded_supplied_reduction,
    ``FourColor.CylinderDarts.innerSite_forward,
    ``FourColor.CylinderDarts.innerSite_backward,
    ``FourColor.CylinderDarts.row_adjacent_cases,
    ``FourColor.FiveCylinder.transport_contribution,
    ``FourColor.FiveCylinder.transport_parity,
    ``FourColor.FiveCylinder.independent,
    ``FourColor.FiveCylinder.cancel,
    ``FourColor.FiveCylinder.supplied_output,
    ``FourColor.FiveCylinder.exact_reduction,
    ``FourColor.FiveCylinder.unbounded_original_supply,
    ``FourColor.FiveCylinder.not_antiprism,
    ``FourColor.FiveCylinder.not_six_column,
    ``FourColor.FiveCylinder.colourable_of_isomorphic,
    ``FourColor.TriangleColourPropagation.propagated_colour,
    ``FourColor.TriangleColourPropagation.not_three_colourable,
    ``FourColor.TriangleColourPropagation.outside_colourable,
    ``FourColor.TriangleColourPropagation.excludes_cancellation,
    ``FourColor.AffineRefinementColouring.local_turn_ne,
    ``FourColor.NativeTriangularCharts.affineColouring,
    ``FourColor.NativeTriangularCharts.refined_simple,
    ``FourColor.ThreeColourEvenDegrees.even,
    ``FourColor.ColouredHoleBoundary.pentagon_root,
    ``FourColor.ColouredHoleBoundary.hexagon_ear,
    ``FourColor.ColouredHoleBoundary.pentagon_choice,
    ``FourColor.ColouredHoleBoundary.hexagon_choice,
    ``FourColor.SaturatedFourthColouring.exists_saturated,
    ``FourColor.ColouredHoleBatch.joint_choice,
    ``FourColor.PolygonColourNormalForm.colourable_iff,
    ``FourColor.PolygonColourNormalForm.nonempty_of_odd,
    ``FourColor.AffinePolygonSupply.complete_reconstruction,
    ``FourColor.IcosahedralPolygonSupply.reduction,
    ``FourColor.IcosahedralPolygonSupply.unbounded,
    ``FourColor.CylinderAffinePolygonSupply.reduction,
    ``FourColor.CylinderAffinePolygonSupply.vertices_lower_bound,
    ``FourColor.SaturatedFourthColouring.exists_saturated_preserving,
    ``FourColor.RegionPolygonSelection.supplied,
    ``FourColor.TerminalTreeSupply.supplied,
    ``FourColor.TerminalTreeSupply.branching_bound,
    ``FourColor.TerminalTreeSupply.Supplied.branches_le,
    ``FourColor.DefectTreeSupply.supplied,
    ``FourColor.TriangularColourFlux.triangle,
    ``FourColor.TriangularStripFlux.of_ambient,
    ``FourColor.TriangularStripFlux.rectangle,
    ``FourColor.PeriodicTriangularStrip.colouring,
    ``FourColor.TriangularStripPhaseObstruction.no_join,
    ``FourColor.PackedColourChecker.proper_sound,
    ``FourColor.PackedColourChecker.agrees_sound,
    ``FourColor.JunctionStripPatterns.valid,
    ``FourColor.JunctionStripPatterns.rails,
    ``FourColor.JunctionFiveChecked.checked,
    ``FourColor.JunctionFive.point_injective,
    ``FourColor.JunctionFive.edge_sound,
    ``FourColor.JunctionFive.edge_complete,
    ``FourColor.JunctionFive.joint_repair,
    ``FourColor.JunctionArms.phase_alignment,
    ``FourColor.JunctionArms.pattern_rails,
    ``FourColor.JunctionArmGraph.colouring,
    ``FourColor.JunctionArmGraph.vertex_count,
    ``FourColor.JunctionArmGraph.coordinate_injective,
    ``FourColor.JunctionArmGraph.coordinate_iff,
    ``FourColor.MinimalTerminalRegion.erase_disconnects,
    ``FourColor.MinimalTerminalRegion.separates_terminals,
    ``FourColor.MinimalTerminalRegion.walk_shortcut_budget,
    ``FourColor.MinimalTerminalRegion.connector_distance_bound,
    ``FourColor.MinimalTerminalRegion.collision_bound,
    ``FourColor.DefectRegionGeometry.supplied,
    ``FourColor.ConnectedRegionObstruction.no_extension,
    ``FourColor.ConnectedRegionObstruction.excludes_cancellation]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.Bulk,
    `FourColor.Present, `FourColor.Configurations,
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
  logInfo m!"Structural polygon filling and joint reconstruction: \
    {roots.length} roots; {all.toList.length} declarations."
