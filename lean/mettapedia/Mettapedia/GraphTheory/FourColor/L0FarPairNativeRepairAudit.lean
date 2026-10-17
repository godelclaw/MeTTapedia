import Mettapedia.GraphTheory.FourColor.L0FarPairNativeRepair
import Lean.Util.CollectAxioms

/-! Audit the direct far-placement plan, actual native geometry and
literal rim reconstruction. Class-count cancellation and complete Four
Colour results are excluded from these proof dependencies. -/

open Lean Elab Command
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let roots : List (Name × List Name) := [
    (``L0FarPairWindow.covers_checked,[]),
    (``L0FarPairWindow.region_conditions,[]),
    (``L0FarPairWindow.literal_extension,[]),
    (``L0FarPairRepair.actual_matching,[]),
    (``L0FarPairRepair.actual_case,[``L0FarPairWindow.covers_checked,``Compositional.BoundaryMatchingEnumeration.exhaustive]),
    (``L0FarPairRepair.prepared_outside,[]),
    (``L0FarPairRepair.reconstructs,[``L0FarPairRepair.actual_case,``L0FarPairWindow.literal_extension,``PortTangleKempeAtomicHistory.History.toAtomic,``L0RimCoclosure.literal_rim]),
    (``L0FarPairTrace.pentagonal_closings,[]),
    (``L0FarPairColours.marked_perimeter,[``L0MarkedPentagonPair.perimeter_active,``L0MarkedPentagonPair.perimeter_adjacent]),
    (``L0FarPairColours.supplied_colours,[``L0FarPairColours.star_of_two]),
    (``L0FarPairSourcePatch.boundary_return,[]),
    (``L0FarPairSourcePatch.occurrence,[]),
    (``L0FarPairSourceNative.outside_noncrossing,[``ComplementaryShoreKempeNoncrossing.physical_mate_noncrossing]),
    (``L0FarPairPath.occurrence,[]),
    (``L0FarPairNativeIso.iso,[]),
    (``L0FarPairNativeIso.iso_boundary,[]),
    (``L0FarPairNativeIso.iso_ordered_word,[``L0FarPairNativeIso.iso_boundary]),
    (``L0FarPairNativeRepair.pulled_local,[]),
    (``L0FarPairNativeRepair.pulled_word,[]),
    (``L0FarPairNativeRepair.repairs,[``L0FarPairRepair.reconstructs,``L0FarPairSourceNative.outside_noncrossing,``L0FarPairNativeIso.iso_ordered_word]),
    (``L0FarPairNativeRepair.clean_marked_pair_rim_repair,[``L0FarPairTrace.pentagonal_closings,``L0FarPairColours.marked_perimeter,``L0FarPairColours.supplied_colours,``L0FarPairNativeRepair.repairs]),
    (``L0FarPairSeparation.vertex_injective,[``L0FarPairSeparation.terminal_sound]),
    (``L0FarPairCornerPotential.constant_delta,[]),
    (``L0FarPairCornerPotential.return_labels,[``L0FarPairCornerPotential.constant_delta]),
    (``L0FarPairCornerPotential.exists_potential,[``RotationConservedFacePotential.exists_facePotential]),
    (``CyclicFiveDualTriangle.common_vertex,[``CyclicFiveDualTriangle.exists_vertex_mem_three_shared_edges_of_dual_triangle]),
    (``L0FarPairReturnFaces.actual_return_cases,[``L0FarPairCornerPotential.return_labels]),
    (``L0FarPairExposure.return25_impossible,[``GoertzelV24CyclicFiveFaceIntersections.edge_eq_of_mem_distinct_orbitFace_pair_of_vertexRotation]),
    (``L0FarPairExposure.return36_impossible,[``GoertzelV24CyclicFiveFaceIntersections.edge_eq_of_mem_distinct_orbitFace_pair_of_vertexRotation]),
    (``L0FarPairExposure.return16_impossible,[``CyclicFiveDualTriangle.common_vertex]),
    (``L0FarPairExposure.nine_ports_leave,[``L0FarPairReturnFaces.actual_return_cases,``L0FarPairExposure.return25_impossible,``L0FarPairExposure.return36_impossible,``L0FarPairExposure.return16_impossible]),
    (``L0FarPairNativeRepair.marked_pair_rim_repair,[``L0FarPairSeparation.vertex_injective,``L0FarPairCornerPotential.exists_potential,``L0FarPairExposure.nine_ports_leave,``L0FarPairNativeRepair.repairs])]
  let allowed : List Name := [``propext,``Classical.choice,``Quot.sound]
  let forbidden : List Name := [
    `sorryAx,
    `Lean.ofReduceBool,
    `FourColor,
    `MettapediaFourColor,
    `Mettapedia.GraphTheory.Basic,
    `Mettapedia.GraphTheory.FourColor.SourceReconstructionClassical,
    `Mettapedia.GraphTheory.FourColor.WheelRepairData,
    `Mettapedia.GraphTheory.FourColor.ExceptionalRepairData,
    `Mettapedia.GraphTheory.FourColor.L0WiredCapPolicy,
    `Mettapedia.GraphTheory.FourColor.L0SignedCountObstruction,
    `Mettapedia.GraphTheory.FourColor.L0BlueWindowCountData,
    `Mettapedia.GraphTheory.FourColor.L0BlueWindowSelection,
    `Mettapedia.GraphTheory.FourColor.PortTangleKempeLocalCount.physical_class_counts,
    `Mettapedia.GraphTheory.FourColor.PortTangleKempeSewnCount.physical_class_counts,
    `Mettapedia.GraphTheory.FourColor.PortTangleKempeFiniteCount,
    `Mettapedia.GraphTheory.FourColor.GoertzelV24MinimalDualTriangleClassification.exists_singleton_primalCut_of_dual_triangle,
    `Mettapedia.GraphTheory.FourColor.GoertzelV24MinimalDualTriangleClassification.exists_vertex_mem_all_crossed_edges_of_dual_triangle,
    `Mettapedia.GraphTheory.FourColor.GoertzelV24MinimalDualTriangleClassification.exists_vertex_mem_three_shared_edges_of_dual_triangle]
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
  logInfo m!"Native far-pair repair with supplied geometry: {roots.length} roots; \
    {all.toList.length} declarations; standard axioms only. Actual source colours \
    and girth separate all eleven vertices. One shared face potential leaves three \
    possible returns; cyclic-five facial incidence excludes each and supplies \
    all nine exposed contacts. Fourteen initial matchings select at most two \
    saturated region phases and reconstruct a literal rim in the same native \
    exterior class. No injection, exposure or favourable future field is an \
    input to the final source theorem. No minimal-counterexample hypothesis, \
    class-count cancellation or complete Four Colour theorem is consumed. \
    Universal marked-source supply remains open."
