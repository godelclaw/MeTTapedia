import MettapediaFourColor.NativeBandSourceFold
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.BandStarGeometry.adjacent,
    ``FourColor.BandStarGeometry.complete,
    ``FourColor.BandStarGeometry.injective,
    ``FourColor.InducedRotationReturn.next_of_arc,
    ``FourColor.InducedRotationReturn.next_three,
    ``FourColor.InducedRotationReturn.next_one,
    ``FourColor.CyclicBoundaryIndex.exists_reverse,
    ``FourColor.CyclicBoundaryIndex.reverse_step,
    ``FourColor.NativeBandCells.Cells.corners,
    ``FourColor.NativeBandCells.Cells.star,
    ``FourColor.NativeBandCells.Cells.degree,
    ``FourColor.NativeBandCells.Cells.point_removed,
    ``FourColor.NativeBandCells.Cells.point_kept,
    ``FourColor.NativeBandCells.Cells.removed_card,
    ``FourColor.NativeBandCells.Cells.frontier,
    ``FourColor.NativeBandCells.Cells.near_distinct,
    ``FourColor.NativeBandCells.Cells.crossing_near,
    ``FourColor.NativeBandCells.Cells.lost_neighbours,
    ``FourColor.NativeBandCells.Cells.ends_injective,
    ``FourColor.NativeBandCells.Cells.lost_card,
    ``FourColor.NativeBandCells.Cells.kept_degree,
    ``FourColor.NativeBandCells.Cells.left_return,
    ``FourColor.NativeBandCells.Cells.right_return,
    ``FourColor.NativeBandCells.Cells.raw_advance,
    ``FourColor.NativeBandCells.Cells.retained_corner,
    ``FourColor.NativeBandCells.Cells.core_face_boundary,
    ``FourColor.NativeBandCells.Cells.successor_retained,
    ``FourColor.NativeBandCells.Cells.surviving_face_step,
    ``FourColor.NativeBandCells.Cells.outside_triangular,
    ``FourColor.NativeBandCells.Cells.border_vertices,
    ``FourColor.NativeBandCells.Cells.border_domain,
    ``FourColor.NativeBandCells.Cells.occurrence,
    ``FourColor.NativeBandCells.Cells.actualCap,
    ``FourColor.NativeBandCells.Cells.actual_regions_disjoint,
    ``FourColor.NativeBandCells.Cells.actual_regions_cover]
  let roots := roots ++ [``FourColor.CappedBand.cap_face_edge,
    ``FourColor.CappedBand.cap_adjacent,
    ``FourColor.CappedBand.capHom,
    ``FourColor.NativeBandSource.cap_kept,
    ``FourColor.NativeBandSource.evaluate_injective,
    ``FourColor.NativeBandSource.evaluate_surjective,
    ``FourColor.NativeBandSource.vertexEquiv,
    ``FourColor.NativeBandSource.vertex_count,
    ``FourColor.NativeBandSource.inverse_index_step,
    ``FourColor.NativeBandSource.caps,
    ``FourColor.NativeBandSource.port_evaluate,
    ``FourColor.NativeBandSource.row_evaluate,
    ``FourColor.NativeBandSource.encode_row,
    ``FourColor.NativeBandSource.edge_from_deleted,
    ``FourColor.NativeBandSource.original_edge,
    ``FourColor.NativeBandSource.originalHom,
    ``FourColor.NativeBandSource.reductionHom,
    ``FourColor.NativeBandSource.reconstruct,
    ``FourColor.NativeBandSource.cap_fixed,
    ``FourColor.NativeBandSource.output_geometry,
    ``FourColor.NativeBandSource.actual_source_darts,
    ``FourColor.NativeBandSource.exact_dart_drop,
    ``FourColor.NativeBandSource.strict_darts]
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
  logInfo m!"Original-source band shortening: {roots.length} roots; {all.toList.length} declarations."
