import Mettapedia.GraphTheory.FourColor.L0NativeTwoFaceRepair
import Mettapedia.GraphTheory.FourColor.L0NativeMinimumPerimeterAudit
import Mettapedia.GraphTheory.FourColor.L0TwoFaceMinimumAudit
import Lean.Util.CollectAxioms

/-! Audit the native source's exact inward cut, finite geometric descent
and its load-bearing use by all three two-face colouring repairs. -/

open Lean Elab Command
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let roots : List (Name × List Name) := [
    (``ShoreInnerFaceTransport.internal_away_from_ports,[]),
    (``ShoreInnerFaceTransport.face_length_away,
      [``ShoreInnerFaceTransport.internal_away_from_ports]),
    (``ShoreInnerFaceTransport.boundary_induced_face_length,
      [``ShoreInnerFaceTransport.face_length_away]),
    (``NativeShorePlanePatch.patch,
      [``NativeShorePlanePatch.outer_simple,``NativeShorePlanePatch.interior_degree]),
    (``NativeShorePlanePatch.portsEquivDegreeTwo,
      [``NativeShorePlanePatch.degree_balance]),
    (``NativeShorePlanePatch.cut_ports_card,[]),
    (``PlanePatchExactTransport.patch,[]),
    (``NativeShoreGraphPatch.graph_patch,
      [``PlanePatchExactTransport.patch]),
    (``NativeShoreGraphPatch.port_base_mem_boundary,[]),
    (``NativeShoreGraphPatch.native_minimum_graph_patches_of_minimum,
      [``L0NativeMinimumPerimeter.minimum_perimeters_of_minimum,
       ``NativeShorePlanePatch.portsEquivDegreeTwo,
       ``NativeShoreGraphPatch.graph_patch,
       ``ShoreInnerFaceTransport.face_length_away]),
    (``GraphShoreIncidenceCount.acyclic_edges_le_vertices,[]),
    (``GraphShoreIncidenceCount.degree_conservation,
      [``GraphShoreIncidenceCount.oppositeBoundary,``GraphShoreIncidenceCount.internal_card]),
    (``GraphShoreIncidenceCount.edgeBoundary_card,[]),
    (``PatchInteriorDensity.interior_vertices_lower,[]),
    (``PatchInteriorDensity.boundary_edges_lower,[]),
    (``PatchInteriorDensity.interior_edges_gt_vertices,
      [``PatchInteriorDensity.interior_vertices_lower,``PatchInteriorDensity.boundary_edges_lower,
       ``GraphShoreIncidenceCount.degree_conservation]),
    (``PatchInteriorDensity.has_cycle_interior,
      [``PatchInteriorDensity.interior_edges_gt_vertices,
       ``GraphShoreIncidenceCount.acyclic_edges_le_vertices]),
    (``PatchInteriorDensity.interior_port_bound,
      [``PatchInteriorDensity.boundary_edges_lower,``PatchInteriorDensity.boundary_retained_balance]),
    (``PlanePatchInwardCut.interior_adj_stays,
      [``NativeShoreGraphPatch.port_base_mem_boundary]),
    (``PlanePatchInwardCut.boundary_card_bound,
      [``PlanePatchInwardCut.interior_adj_stays,``PatchInteriorDensity.interior_port_bound,
       ``GraphShoreIncidenceCount.edgeBoundary_card]),
    (``PlanePatchInwardCut.interior_cycle,
      [``PatchInteriorDensity.has_cycle_interior]),
    (``PlanePatchInwardCut.interior_card_lt,[]),
    (``PlanePatchInwardCut.smaller_cut,
      [``PlanePatchInwardCut.boundary_card_bound,``PlanePatchInwardCut.interior_cycle,
       ``PlanePatchInwardCut.interior_card_lt,``GraphShoreIncidenceCount.mem_edgeBoundary]),
    (``NativeCyclicFive.minimum_width_shore,[]),
    (``NativeCyclicFive.no_small_cut,
      [``NativeCyclicFive.minimum_width_shore,
       ``NativeShoreGraphPatch.native_minimum_graph_patches_of_minimum,
       ``PlanePatchInwardCut.smaller_cut]),
    (``NativeCyclicFive.cyclic_five,[``NativeCyclicFive.no_small_cut]),
    (``L0NativeTwoFaceRepair.canonical_pair_repairs,
      [``NativeCyclicFive.cyclic_five,``L0TwoFaceMinimumRepair.canonical_pair_repairs]),
    (``L0NativeTwoFaceRepair.canonical_pair_literal_rim,
      [``NativeCyclicFive.cyclic_five,``L0RimCoclosure.class_ready_iff_rim,
       ``L0TwoFaceMinimumRepair.canonical_pair_repairs]),
    (``L0NativeTwoFaceRepair.trapped_class_supplies_larger_minimum,
      [``NativeCyclicFive.cyclic_five,
       ``L0TwoFaceMinimumRepair.trapped_class_supplies_larger_minimum])]
  let allowed : List Name := [``propext,``Classical.choice,``Quot.sound]
  let forbidden : List Name := [
    `Mettapedia.GraphTheory.FourColor.GoertzelV24TwoEdgeCutMinimality.GraphBackedVertexMinimalTaitCounterexample,
    `sorryAx,`Lean.ofReduceBool,`FourColor,`MettapediaFourColor,
    `Mettapedia.GraphTheory.Basic,
    `Mettapedia.GraphTheory.FourColor.SourceReconstructionClassical,
    `Mettapedia.GraphTheory.FourColor.WheelRepairData,
    `Mettapedia.GraphTheory.FourColor.ExceptionalRepairData,
    `Mettapedia.GraphTheory.FourColor.L0SignedCountObstruction]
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
  logInfo m!"Native cyclic-five source geometry and repair consumer: {roots.length} roots; \
    {all.toList.length} declarations; standard axioms only. Exact source-face \
    inheritance supplies the inner patch periods. Euler and actual edge incidence \
    force an interior cycle; deleting the literal boundary produces an actual \
    source cut with at most its length minus the old ports. Edge width and \
    chosen-shore size give strict finite descent. Native geometry supplies \
    cyclic-five connectivity to all three two-face repair positions and their \
    literal larger-rim reconstruction. No noncolourable minimality, complete \
    Four Colour theorem or new colouring table is used. Larger-region Kempe \
    selection and the universal L0 contract remain open."
