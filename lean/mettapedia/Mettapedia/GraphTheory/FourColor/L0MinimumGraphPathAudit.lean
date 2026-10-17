import Mettapedia.GraphTheory.FourColor.L0MinimumGraphPath
import Mettapedia.GraphTheory.FourColor.L0MinimumEndFacesAudit
import Lean.Util.CollectAxioms

/-! Audit the same native minimum, the three actual shared-edge positions,
all original path darts and the unchanged full colouring witness. These
correspondences do not assume or prove successful repair. -/

open Lean Elab Command
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let roots : List (Name × List Name) := [
    (``L0MinimumEndFaces.shared_dart_of_two_faces,[``RotationFaceDual.dart_of_adj]),
    (``L0MinimumPairPositions.next_end_edge,[]),
    (``L0MinimumPairPositions.shared_edge_positions,[``L0MinimumEndFaces.shared_dart_of_two_faces]),
    (``L0MinimumPairPositions.trapped_class_supplies_position_or_larger_minimum,[``L0MinimumEndFaces.trapped_class_supplies_two_pentagon_minimum,``L0MinimumPairPositions.shared_edge_positions]),
    (``L0MinimumPathAlignment.cornerPort_phi,[]),
    (``L0MinimumPathAlignment.pathAtBlue_map,[]),
    (``L0MinimumPathAlignment.cornerPort_map,[``L0MinimumPathAlignment.cornerPort_phi]),
    (``L0MinimumPathAlignment.original_path,[]),
    (``L0MinimumPathAlignment.original_corner,[``L0MinimumPathAlignment.cornerPort_phi]),
    (``L0MinimumPathAlignment.original_path_at_position,[``L0MinimumPathAlignment.original_corner,``L0MinimumPathAlignment.original_path]),
    (``L0PairTracePathAlignment.last_corner_path,[]),
    (``L0PairTracePathAlignment.first_corner_path,[]),
    (``L0PairTracePathAlignment.middle_corner_path,[]),
    (``L0MinimumGraphPath.tracePath_corner,[``L0PairTracePathAlignment.last_corner_path,``L0PairTracePathAlignment.first_corner_path,``L0PairTracePathAlignment.middle_corner_path]),
    (``L0MinimumGraphPath.graph_cubic3,[``GoertzelV24RotationSystemPrimalGraphBacking.primalDartEquiv_rho]),
    (``L0MinimumGraphPath.graphField_read,[``GoertzelV24RotationSystemPrimalColorTransport.graphEdgeColoring_apply]),
    (``L0MinimumGraphPath.graphField_tait,[``GoertzelV24RotationSystemPrimalColorTransport.graphEdgeColoring_isTait]),
    (``L0MinimumGraphPath.original_path_in_repair_trace,[``L0MinimumGraphPath.tracePath_corner,``L0MinimumPathAlignment.original_path_at_position,``L0MinimumPathAlignment.pathAtBlue_map,``L0MinimumPathAlignment.cornerPort_map]),
    (``L0MinimumGraphPath.original_path_field,[``L0MinimumGraphPath.original_path_in_repair_trace,``L0MinimumGraphPath.graphField_read]),
    (``L0MinimumGraphPath.trapped_class_supplies_aligned_pair_or_larger_minimum,[``L0MinimumPairPositions.trapped_class_supplies_position_or_larger_minimum,``L0MinimumGraphPath.original_path_in_repair_trace])]
  let allowed : List Name := [``propext,``Classical.choice,``Quot.sound]
  let forbidden : List Name := [
    `sorryAx,`Lean.ofReduceBool,`FourColor,`MettapediaFourColor,
    `Mettapedia.GraphTheory.Basic,
    `Mettapedia.GraphTheory.FourColor.SourceReconstructionClassical,
    `Mettapedia.GraphTheory.FourColor.WheelRepairData,
    `Mettapedia.GraphTheory.FourColor.ExceptionalRepairData,
    `Mettapedia.GraphTheory.FourColor.L0SignedCountObstruction,
    `Mettapedia.GraphTheory.FourColor.L0WiredCapPolicy,
    `Mettapedia.GraphTheory.FourColor.L0BlueWindowSelection,
    `Mettapedia.GraphTheory.FourColor.L0FarPairNativeRepair,
    `Mettapedia.GraphTheory.FourColor.L0MarkedPairNativeRepair,
    `Mettapedia.GraphTheory.FourColor.L0MarkedPentagonNative,
    `Mettapedia.GraphTheory.FourColor.AlternatingFaceRegionParity.even_pentagons]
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
  logInfo m!"Native minimum path alignment: {roots.length} roots; \
    {all.toList.length} declarations; standard axioms only. The same native \
    whole-class minimum supplies one of three actual shared-edge positions \
    or a region with at least three faces. Every original path dart and all \
    six ordered ports agree with the selected graph-backed repair trace; \
    the full proper colouring is transported from the same source witness. \
    No successful exchange, small minimum, scoped repair theorem or complete \
    Four Colour theorem supplies this result. Repair-history transfer and \
    larger-region exchange remain separate; unrestricted L0 remains open."
