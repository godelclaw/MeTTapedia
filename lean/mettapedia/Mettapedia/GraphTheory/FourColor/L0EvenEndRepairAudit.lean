import Mettapedia.GraphTheory.FourColor.L0QuadrilateralEndGeometry
import Mettapedia.GraphTheory.FourColor.L0ConnectedBoundary
import Mettapedia.GraphTheory.FourColor.L0QuadrilateralEndFinish
import Mettapedia.GraphTheory.FourColor.PartialOpenFaceReturn
import Mettapedia.GraphTheory.FourColor.PortFaceReturnSeparation
import Mettapedia.GraphTheory.FourColor.JointWireMatchingObstruction
import Lean.Util.CollectAxioms

/-! Audit of the uniform alternating-end repair, its literal smaller
witnesses, and the exact embedded quadrilateral-end occurrence. -/

open Lean Elab Command Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let roots : List (Name × List Name) := [
    (``Compositional.NoncrossingInterval.closed_interval, []),
    (``Compositional.NoncrossingInterval.even_interval,
      [``Compositional.NoncrossingInterval.closed_interval,
       ``MatchingParity.even_card_of_closed_of_involutive]),
    (``CubicPathTangle.field_proper_iff,
      [``FullereneL0ColourContract.proper_iff_vertex_triples]),
    (``L0EvenEndRepair.partner_cases,
      [``Compositional.NoncrossingInterval.even_interval]),
    (``L0EvenEndRepair.selection_closed,
      [``Compositional.NoncrossingInterval.closed_interval]),
    (``L0EvenEndRepair.path_extension, []),
    (``L0EvenEndRepair.literal_extension,
      [``L0EvenEndRepair.path_extension, ``L0EvenEndRepair.core_extension,
       ``GoertzelV24PortTangleGluing.gluingEquiv]),
    (``L0EvenEndRepair.canonical_smaller_witness,
      [``L0EvenEndRepair.smaller_path, ``GoertzelV24PortTangleGluing.gluingEquiv]),
    (``L0EvenEndRepair.strict_vertex_difference, []),
    (``L0EvenEndRepair.physical_repair,
      [``L0EvenEndRepair.literal_extension, ``L0EvenEndRepair.selection_closed,
       ``PortTangleKempeHistory.boundarySwitch_history]),
    (``L0QuadrilateralEndRepair.familyIso, []),
    (``L0QuadrilateralEndRepair.physical_repair,
      [``L0WiredEvenEndRepair.unwired_repair, ``L0WiredEvenEndRepair.physical_repair,
       ``L0QuadrilateralEndRepair.familyIso]),
    (``L0QuadrilateralEndGeometry.closing, []),
    (``L0QuadrilateralEndGeometry.vertex_injective,
      [``PartialCubicDartSeparation.Realization.separatesWith_sound]),
    (``L0QuadrilateralEndGeometry.recognized,
      [``L0QuadrilateralEndGeometry.vertex_injective,
       ``PartialCubicDartSeparation.Realization.unpaired_leaves_of_internalSix]),
    (``L0QuadrilateralEndGeometry.occurrence,
      [``OpenTangleIsomorphism.ofRetainedDarts]),
    (``L0QuadrilateralEndGeometry.actual_occurrence,
      [``L0QuadrilateralEndGeometry.recognized, ``L0QuadrilateralEndGeometry.occurrence]),
    (``L0QuadrilateralEndGeometry.period_of_reduced_end_four,
      [``L0NativeEndFaces.perimeter_change]),
    (``L0ConnectedBoundary.reversed_return,
      [``OpenTangleEulerPresentation.defect_nonneg, ``L0ShoreBoundary.spherical_mass]),
    (``OpenTanglePrimalShore.iso,
      [``OpenTangleIsomorphism.ofRetainedDarts]),
    (``OpenOccurrenceNoncrossing.physical_noncrossing,
      [``OpenTanglePrimalShore.iso, ``OpenTanglePrimalShore.compose,
       ``PartialPortKempeRoutes.exposed_noncrossing,
       ``PartialPortKempeRoutes.noncrossing,
       ``L0OriginalMinimumSupply.physical_mate_map]),
    (``L0SingleFaceEndWord.single_face_word,
      [``L0SingleFaceEndWord.outgoing_purple]),
    (``L0QuadrilateralEndField.field_proper, []),
    (``L0QuadrilateralEndField.common_bases, []),
    (``L0QuadrilateralEndField.raw_port_reading,
      [``L0QuadrilateralEndField.common_bases]),
    (``L0QuadrilateralEndField.supplied_word,
      [``L0QuadrilateralEndField.raw_port_reading, ``L0SingleFaceEndWord.single_face_word]),
    (``L0QuadrilateralEndFinish.patch_return, []),
    (``L0QuadrilateralEndFinish.patch_connected, []),
    (``L0QuadrilateralEndFinish.noncrossing,
      [``OpenOccurrenceNoncrossing.physical_noncrossing,
       ``PortTangleKempeRestriction.mate_unindex]),
    (``L0QuadrilateralEndFinish.single_face_reconstructs,
      [``L0QuadrilateralEndRepair.physical_repair, ``L0QuadrilateralEndField.supplied_word,
       ``L0QuadrilateralEndField.field_proper, ``L0QuadrilateralEndFinish.noncrossing,
       ``OpenTangleClosedWitness.glueOpen_full, ``OpenTangleVertexOccurrence.colorable_iff]),
    (``PortTangleWireClosure.coloringEquiv,
      [``PortTangleWireClosure.expose_close, ``PortTangleWireClosure.close_expose]),
    (``L0WiredEvenEndRepair.equal_initial_ports, []),
    (``L0WiredEvenEndRepair.boundary_injective, []),
    (``L0WiredEvenEndRepair.mate_involutive,
      [``GoertzelV24PortTanglePhysicalKempeClosure.physicalMate_involutive]),
    (``L0WiredEvenEndRepair.mate_active, [``L0WiredEvenEndRepair.wire_purple]),
    (``L0WiredEvenEndRepair.exterior_selection_closed, []),
    (``L0WiredEvenEndRepair.wire_after, []),
    (``L0WiredEvenEndRepair.smaller_wire_separated,
      [``L0EvenEndRepair.canonical_smaller_witness]),
    (``L0WiredEvenEndRepair.canonical_closed_smaller_witness,
      [``PortTangleWireClosure.close_proper, ``L0EvenEndRepair.canonical_smaller_witness]),
    (``L0WiredEvenEndRepair.physical_repair,
      [``PortTangleWireClosure.close_proper, ``L0EvenEndRepair.literal_extension,
       ``L0EvenEndRepair.selection_closed, ``L0WiredEvenEndRepair.wire_after,
       ``PortTangleKempeHistory.boundarySwitch_history]),
    (``L0WiredEvenEndRepair.unwired_repair,
      [``L0WiredEvenEndRepair.physical_repair]),
    (``PartialOpenFaceReturn.opposite_face_next,
      [``PartialOpenFaceReturn.interior_step, ``PartialOpenFaceReturn.boundary_step]),
    (``PortFaceReturnSeparation.no_disjoint_trail,
      [``PortFaceReturnSeparation.labels_iterate]),
    (``JointWireMatchingObstruction.countermodel,
      [``JointWireMatchingObstruction.involutions, ``JointWireMatchingObstruction.exact_union,
       ``JointWireMatchingObstruction.disjoint_domains, ``JointWireMatchingObstruction.separate_noncrossing,
       ``JointWireMatchingObstruction.joint_crosses, ``JointWireMatchingObstruction.retained_word]),
    (``PartialOpenTangleOccurrence.Frame.wire_exists, []),
    (``PartialOpenTangleOccurrence.Frame.wireMate_involutive,
      [``PartialOpenTangleOccurrence.Frame.wireMate_eq]),
    (``PartialOpenTangleOccurrence.Frame.exposed, []),
    (``PartialOpenTangleOccurrence.Frame.opposite_face_next,
      [``PartialOpenFaceReturn.opposite_face_next]),
    (``PartialOpenTanglePrimalFrame.inside_paths,
      [``PartialOpenTanglePrimalFrame.reachable, ``PartialOpenTanglePrimalFrame.mapped_edges_recorded]),
    (``PartialPortKempeMatching.sidePaths_disjoint,
      [``GoertzelV24PortTanglePrimalKempeGraph.walk_edges_disjoint_of_not_kempeConnected]),
    (``PartialPortKempeRoutes.disjoint,
      [``PartialPortKempeMatching.sidePaths_disjoint, ``PartialPortKempeRoutes.port_edges]),
    (``PartialPortKempeRoutes.routes,
      [``PartialPortKempeRoutes.trail, ``PartialPortKempeRoutes.disjoint]),
    (``PortRoutedMatching.noncrossing,
      [``PortFaceReturnSeparation.no_disjoint_trail]),
    (``PartialPortKempeRoutes.noncrossing,
      [``PortRoutedMatching.noncrossing, ``PartialPortKempeRoutes.routes,
       ``PartialOpenTangleOccurrence.Frame.opposite_face_next,
       ``PartialOpenTanglePrimalFrame.inside_paths]),
    (``PartialPortKempeRoutes.exposed_noncrossing,
      [``PartialPortKempeRoutes.noncrossing, ``PartialOpenTangleOccurrence.ofIso])]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let forbidden : List Name := [
    `sorryAx, `Lean.ofReduceBool, `FourColor, `MettapediaFourColor,
    `Mettapedia.GraphTheory.Basic,
    `Mettapedia.GraphTheory.FourColor.SourceReconstructionClassical,
    `Mettapedia.GraphTheory.FourColor.WheelRepairData,
    `Mettapedia.GraphTheory.FourColor.ExceptionalRepairData,
    `Mettapedia.GraphTheory.FourColor.L0WiredCapData,
    `Mettapedia.GraphTheory.FourColor.ComplementaryShoreKempeNoncrossing.physical_mate_noncrossing]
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
  logInfo m!"Alternating-end repair: {roots.length} roots; {all.toList.length} declarations; \
    standard axioms only. One noncrossing interval exchange and two rim \
    colourings reconstruct an unbounded path family, including arbitrary \
    finite retained wire sets with their joint equalities. Actual partial \
    embedded frames supply the joint matching and its noncrossing law \
    through disjoint current routes. Both smaller canonical \
    fields and the four-vertex difference are checked. The quadrilateral \
    end has an exact eleven-vertex, seven-port embedded occurrence under \
    internal-six geometry. A single marked quadrilateral face supplies its \
    actual word and reconstructs the original larger map. No original configuration repairs, complete Four \
    Colour theorem or bulk repair table is used. General minimum-obstruction \
    supply and finish-or-strict-descent remain open."
