import MettapediaFourColor.TwoChordFamilyGeometry
import MettapediaFourColor.TwoChordConstructiveFamily
import Lean.Util.CollectAxioms

/-!
# Geometry, successful joint choices and failed prescribed-witness transport

The constructive family and its native reductions use no noncolourability,
complete Four Colour theorem or original configuration certificate. The
geometric roots do not use colouring. The negative roots do not use the
new successful field. Both sides concern the same actual cap incidences.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let geometry := [``FourColor.TwoChordCap.certified,
    ``FourColor.TwoChordCap.projection,
    ``FourColor.TwoChordCap.cluster_connected,
    ``FourColor.TwoChordCap.actual_quotient,
    ``FourColor.TwoChordCap.native_geometry,
    ``FourColor.TwoChordJointFamily.sphere,
    ``FourColor.TwoChordJointFamily.unbounded,
    ``FourColor.TwoChordJointFamily.degree_domain,
    ``FourColor.TwoChordJointFamily.joint_quotient,
    ``FourColor.TwoChordJointFamily.native_steps,
    ``FourColor.TwoChordJointFamily.total_dart_balance,
    ``FourColor.AnnularCollar.certified,
    ``FourColor.AnnularCollar.projection,
    ``FourColor.AnnularCollar.connected_cluster,
    ``FourColor.AnnularCollar.native_geometry,
    ``FourColor.AnnularCollar.reassociation,
    ``FourColor.AnnularCollar.wave_map,
    ``FourColor.AnnularCollar.renewed_guards,
    ``FourColor.AnnularCollar.star_transport,
    ``FourColor.AnnularCollar.dart_rotation,
    ``FourColor.AnnularCollar.dart_edge,
    ``FourColor.AnnularCollar.dart_outer,
    ``FourColor.AnnularCollar.long_cluster_connected,
    ``FourColor.AnnularCollar.long_exterior_connected,
    ``FourColor.AnnularCollar.long_planar,
    ``FourColor.AnnularCollar.long_admissible,
    ``FourColor.AnnularCollar.long_strict_darts,
    ``FourColor.TwoChordJointFamily.collar_rotation,
    ``FourColor.TwoChordJointFamily.Locked88.geometric_domain,
    ``FourColor.TwoChordJointFamily.Locked88.sphere]
  let positive := [``FourColor.OrderedGreedyColouring.colouring,
    ``FourColor.TwoChordCap.capField,
    ``FourColor.TwoChordCap.free_palindrome,
    ``FourColor.TwoChordCap.boundary_profile,
    ``FourColor.BinaryBoundaryAnnulus.assemble,
    ``FourColor.BinaryBoundaryAnnulus.terminalField,
    ``FourColor.AnnularCollar.repairs,
    ``FourColor.AnnularCollar.native_reconstruction,
    ``FourColor.AnnularCollar.step,
    ``FourColor.AnnularCollar.iterate,
    ``FourColor.BinaryCollarHistory.commutes,
    ``FourColor.BinaryCollarHistory.nativeField_proper,
    ``FourColor.BinaryCollarHistory.long_commutes,
    ``FourColor.BinaryCollarHistory.longNativeField_proper,
    ``FourColor.AnnularCollar.longNativeField_proper,
    ``FourColor.AnnularCollar.long_native_reconstruction,
    ``FourColor.TwoChordConstructiveFamily.closed_induction,
    ``FourColor.TwoChordJointFamily.colouring,
    ``FourColor.TwoChordJointFamily.firstNativeField_proper,
    ``FourColor.TwoChordJointFamily.secondNativeField_proper,
    ``FourColor.TwoChordJointFamily.joint_reconstructs,
    ``FourColor.TwoChordJointFamily.every_length_supplied,
    ``FourColor.TwoChordJointFamily.compatible_native_caps,
    ``FourColor.TwoChordJointFamily.compatible_native_collars,
    ``FourColor.TwoChordJointFamily.even_consumer,
    ``FourColor.TwoChordJointFamily.odd_consumer]
  let negative := [``FourColor.TwoChordCap.boundary_high,
    ``FourColor.TwoChordCap.no_two_colour_row,
    ``FourColor.TwoChordCap.prescribed_witness_obstruction,
    ``FourColor.TwoChordJointFamily.wrong_terminal_witness]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.Bulk,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.WheelComplete,
    `FourColor.P2Replay62, `FourColor.DiamondProfileData,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `FourColor.check_reducible_valid, `FourColor.check_reducible_valid_num,
    `FourColor.check_reducible_valid_at, `FourColor.reducible_all,
    `FourColor.MinimalExceptionalEmbedding, `FourColor.ReferenceEvenWheelExclusion,
    `FourColor.ReferenceJointWheelExclusion, `FourColor.Hypermap.MinimalCounterExample,
    `FourColor.ThetaWheelFiveSevenExample.baseColour,
    `FourColor.ThetaWheelFiveSevenExample.colouring,
    `FourColor.ThetaWheelSevenSevenExample.baseColour,
    `FourColor.ThetaWheelSevenSevenExample.colouring,
    `FourColor.JointWheelEightExample.baseColour,
    `FourColor.JointWheelEightExample.colouring,
    (Name.str `Mettapedia.GraphTheory.FourColor.GoertzelV24TwoEdgeCutMinimality
      "GraphBackedVertexMinimalTaitCounterexample")]
  let geometricForbidden := [``FourColor.OrderedGreedyColouring.colouring,
    ``FourColor.TwoChordCap.capField, ``FourColor.TwoChordCap.coreField,
    ``FourColor.TwoChordCap.freeValue, `FourColor.BinaryBoundaryAnnulus,
    ``FourColor.InducedCoreReconstruction.reconstruct,
    ``FourColor.ThetaWheelListRepair.repair, ``FourColor.EvenWheelListRepair.repair,
    ``FourColor.ChordedThetaListRepair.repair, ``FourColor.RimPatchRepair.reconstruct,
    ``FourColor.AlternatingAnnularBand.colouring, ``FourColor.MixedCapFamily.repairs]
  let negativeForbidden := [``FourColor.TwoChordCap.capField,
    ``FourColor.TwoChordCap.coreField, ``FourColor.TwoChordCap.freeValue,
    ``FourColor.TwoChordJointFamily.colouring,
    ``FourColor.TwoChordJointFamily.middleField,
    ``FourColor.BinaryBoundaryAnnulus.terminalField]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut all : NameSet := {}
  for root in geometry ++ positive ++ negative do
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
        if geometry.contains root && geometricForbidden.any (·.isPrefixOf name) then
          throwError m!"Colouring used by geometric root {root}: {name}"
        if negative.contains root && negativeForbidden.any (·.isPrefixOf name) then
          throwError m!"Successful field used by negative root {root}: {name}"
        if let some info := env.find? name then
          todo := info.getUsedConstantsAsSet.toList ++ todo
    let required :=
      if root == ``FourColor.TwoChordJointFamily.joint_reconstructs then
        [``FourColor.TwoChordCap.free_palindrome,
         ``FourColor.OrderedGreedyColouring.colouring,
         ``FourColor.BinaryBoundaryAnnulus.assemble,
         ``FourColor.BinaryBoundaryAnnulus.terminalField]
      else if root == ``FourColor.TwoChordJointFamily.native_steps then
        [``FourColor.SingleClusterCarrier.planar_and_faithful,
         ``FourColor.QuotientDartGeometry.strict_darts]
      else if root == ``FourColor.AnnularCollar.repairs then
        [``FourColor.EvenWheelListRepair.repair]
      else if root == ``FourColor.TwoChordJointFamily.firstNativeField_proper ||
          root == ``FourColor.TwoChordJointFamily.secondNativeField_proper ||
          root == ``FourColor.BinaryCollarHistory.nativeField_proper ||
          root == ``FourColor.BinaryCollarHistory.longNativeField_proper ||
          root == ``FourColor.AnnularCollar.longNativeField_proper then
        [``FourColor.QuotientDartFieldLift.proper]
      else if root == ``FourColor.TwoChordJointFamily.compatible_native_collars then
        [``FourColor.BinaryCollarHistory.long_commutes,
         ``FourColor.AnnularCollar.long_planar,
         ``FourColor.AnnularCollar.long_strict_darts,
         ``FourColor.AnnularCollar.renewed_guards]
      else if root == ``FourColor.AnnularCollar.long_native_reconstruction then
        [``FourColor.QuotientDartColoring.coloring_dart,
         ``FourColor.SingleClusterCarrier.planar_and_faithful,
         ``FourColor.EvenWheelListRepair.repair]
      else []
    for dependency in required do
      unless seen.contains dependency do
        throwError m!"Missing load-bearing dependency in {root}: {dependency}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
  logInfo m!"Joint boundary family: {geometry.length} geometry roots; \
    {positive.length} constructive roots; {negative.length} obstruction roots; \
    {all.toList.length} declarations. Standard axioms only; no complete theorem, \
    reference minimality, original certificate or example-colouring table. \
    Geometry and failed witness transport are independently checked."
