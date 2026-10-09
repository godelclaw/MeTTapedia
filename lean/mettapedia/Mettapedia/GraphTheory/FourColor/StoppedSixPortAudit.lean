import Mettapedia.GraphTheory.FourColor.StoppedSixPortCoverage
import Lean.Util.CollectAxioms

/-! Exact stopping-cap geometry and phase-aligned family coverage retain
literal operations and shared witnesses. Their dependency closure excludes
complete colouring endpoints and earlier supplied-colouring consumers. -/

open Lean Elab Command
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let roots : List (Name × List Name) := [
    (``StoppedRowC32RingOccurrence.occurrence,
      [``StoppedRowC32RingOccurrence.incidence_checked,
       ``OpenTangleIsomorphism.ofRetainedDarts]),
    (``StoppedRowC32RingOccurrence.matching_literal,
      [``StoppedRowC32RingOccurrence.raw_port_checked]),
    (``StoppedRowC32RingOccurrence.assembly_rotation, []),
    (``StoppedRowC32Geometry.face_count, [``StoppedRowC32Geometry.faces_checked]),
    (``StoppedRowC32Geometry.source_class,
      [``StoppedRowC32Geometry.source_euler,
       ``StoppedRowC32Geometry.source_connected,
       ``StoppedRowC32Geometry.source_rotationCyclic,
       ``StoppedRowC32Geometry.source_bridgeFree]),
    (``StoppedRowC32Geometry.source_fullerene,
      [``StoppedRowC32Geometry.face_size_checked,
       ``StoppedRowC32Geometry.source_twoSided]),
    (``GoertzelV24OpenTangleBoundaryReindexColor.reindexedLeftComposite_class,
      [``GoertzelV24OpenTangleBoundaryReindexColor.reindexedLeftCompositeDartEquiv_rotation,
       ``RotationSystemExactTransport.mapClass]),
    (``StoppedSixPortCorridor.map_class,
      [``StoppedRowC32Geometry.source_class,
       ``ZigzagRing.phaseClosed_class]),
    (``StoppedSixPortCorridor.local_deletion,
      [``SerialTwoRowDeletion.retainedStars]),
    (``StoppedSixPortCorridor.local_reduction,
      [``StoppedSixPortCorridor.local_deletion,
       ``StoppedSixPortCorridor.strict_decrease,
       ``ZigzagRing.phaseClosed_reconstruct]),
    (``StoppedSixPortCorridor.two_deletions,
      [``SerialTwoRowDeletion.RetainedStars.comp]),
    (``StoppedSixPortCorridor.two_reconstructions,
      [``ZigzagRing.phaseClosed_reconstruct_twice]),
    (``StoppedSixPortCorridor.occurrence,
      [``StoppedSixPortCorridor.cap_edges_checked,
       ``StoppedSixPortCorridor.cap_ports_checked,
       ``StoppedRowC32RingOccurrence.matching_literal]),
    (``StoppedSixPortCorridor.occurrence_rotation, []),
    (``StoppedSixPortCorridor.terminal_from_smaller,
      [``StoppedRowC32UniversalRepair.every_smaller_colouring]),
    (``StoppedSixPortCorridor.terminal_colorable,
      [``StoppedRowC32Classification.canonical_proper,
       ``StoppedRowC32UniversalRepair.every_smaller_colouring]),
    (``StoppedSixPortCorridor.recognized_aligned_branch,
      [``StoppedSixPortCorridor.occurrence,
       ``StoppedSixPortCorridor.map_class,
       ``StoppedSixPortCorridor.terminal_colorable,
       ``ZigzagRing.phaseClosed_reconstruct_many]),
    (``StoppedSixPortCorridor.unbounded_branch,
      [``StoppedSixPortCorridor.aligned_even_height_colorable])]
  let forbidden : List Name := [
    `FourColor, `MettapediaFourColor, `Lean.ofReduceBool,
    `Mettapedia.GraphTheory.FourColor.DualTruncateColoring,
    `Mettapedia.GraphTheory.FourColor.DualTruncateResidualCertificates.Residual2.target_tait,
    `Mettapedia.GraphTheory.FourColor.GoertzelV24FiveTubeExclusion,
    `Mettapedia.GraphTheory.FourColor.ZigzagRing.five_tube_normalize,
    `Mettapedia.GraphTheory.FourColor.ZigzagRing.tube_support_eq,
    `Mettapedia.GraphTheory.FourColor.StoppedRowCommandConsumers.ChordedC32.smaller_tait,
    `Mettapedia.GraphTheory.FourColor.StoppedRowCommandConsumers.ChordedC32.reconstructed_tait,
    `Mettapedia.GraphTheory.FourColor.StoppedRowCommandConsumers.ChordedC32.repair_result,
    `Mettapedia.GraphTheory.FourColor.StoppedRowCommandConsumers.Residual228.repair_result]
  let mut inspected : NameSet := {}
  for (root, required) in roots do
    let mut seen : NameSet := {}
    let mut todo := [root]
    while !todo.isEmpty do
      let name := todo.head!
      todo := todo.tail!
      if !seen.contains name then
        seen := seen.insert name
        inspected := inspected.insert name
        if let some info := env.find? name then
          todo := info.getUsedConstantsAsSet.toList ++ todo
    for name in required do
      unless seen.contains name do
        throwError m!"Required dependency {name} is absent from {root}"
    for name in seen.toList do
      if forbidden.any (·.isPrefixOf name) then
        throwError m!"Forbidden dependency in {root}: {name}"
    let axioms ← liftCoreM <| collectAxioms root
    for name in axioms do
      unless allowed.contains name do
        throwError m!"Unexpected axiom in {root}: {name}"
    logInfo m!"Audited {root}: {axioms.toList}"
  logInfo m!"Stopping-cap geometry and aligned coverage: {roots.length} roots; \
    {inspected.toList.length} declarations in the combined dependency closure; \
    complete Four Colour, supplied-colouring consumers and finite tube stabilization absent."
