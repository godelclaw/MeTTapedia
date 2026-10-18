import MettapediaFourColor.ReferenceP2Exterior
import Lean.Util.CollectAxioms

/-! Dependency audit of the original-dart interpretation and its geometric
minimality consumer. Configuration repairs and the completed Four Colour
theorem are excluded from the logical dependency closure. -/

open Lean Elab Command FourColor
open Mettapedia.GraphTheory.FourColor
open GoertzelV24FourEdgeCutGluing

run_cmd do
  let env ← getEnv
  let roots : List (Name × List Name) := [
    (``ReferenceRotationRealization.minimal_realization,
      [``ReferenceRotationRealization.sourceMap_eq,
       ``ReferenceRotationRealization.phi_eq_face,
       ``ReferenceRotationRealization.minimal_loopless]),
    (``ReferenceRotationRealization.faceOrbit_card,
      [``ReferenceRotationRealization.phi_eq_face]),
    (``ReferenceRotationRealization.strict_dart_descent,
      [``ReferenceRotationRealization.dart_card]),
    (``ReferenceRotationRealization.minimal_mapClass,
      [``ReferenceRotationRealization.primal_connected,
       ``ReferenceRotationRealization.euler,
       ``ReferenceRotationRealization.faces_two_sided]),
    (``ReferenceRotationRealization.minimal_not_tait,
      [``SourceConstruction.reference_colouring_of_tait,
       ``ReferenceRotationRealization.sourceMap_eq]),
    (``ReferenceRotationRealization.minimal_smaller_tait,
      [``ReferenceRotationRealization.strict_dart_descent,
       ``ReferenceRotationRealization.sourceMap_admitted,
       ``SourceConstruction.taitColoring,
       ``SourceConstruction.taitColoring_nonzero]),
    (``ReferenceRotationRealization.minimal_simple,
      [``SphericalCubicEndpointSimplicity.endpoints_injective,
       ``ReferenceRotationRealization.faceOrbit_card]),
    (``ReferenceRotationRealization.minimal_twenty_vertices,
      [``GoertzelV24FaceOrbitIncidence.sum_card_orbitFaceDarts_eq_card_darts,
       ``ReferenceRotationRealization.faceOrbit_card]),
    (``ReferenceRotationRealization.minimal_graphbacked,
      [``ReferenceRotationRealization.minimal_not_tait,
       ``ReferenceRotationRealization.minimal_smaller_tait,
       ``RotationSystemExactTransport.mapClass,
       ``RotationGraphKempeTransport.adjacencyIso]),
    (``ReferenceRotationRealization.minimal_cyclic_five,
      [``ReferenceRotationRealization.minimal_graphbacked,
       ``cyclicallyFiveEdgeConnected_of_vertexMinimalTaitCounterexample]),
    (``ReferenceP2Exterior.backed_face_card,
      [``ReferenceRotationRealization.faceOrbit_card,
       ``RotationSystemExactTransport.faceOrbit_card]),
    (``ReferenceP2Exterior.smaller_coloured,
      [``ReferenceRotationRealization.minimal_smaller_tait,
       ``L0PentagonPairRecognition.recognize,
       ``L0ExteriorConnectivity.smaller_geometry]),
    (``ReferenceP2Exterior.joint_starting_field,
      [``ReferenceP2Exterior.smaller_coloured,
       ``OpenTangleClosedWitness.restrictOpen]),
    (``ReferenceP2Exterior.no_rim,
      [``L0PentagonPairRecognition.reassemble_colouring,
       ``ReferenceRotationRealization.minimal_graphbacked]),
    (``ReferenceP2Exterior.no_ready,
      [``L0RimCoclosure.physical_ready_repair,
       ``L0OriginalMinimumSupply.exterior_noncrossing,
       ``ReferenceP2Exterior.no_rim]),
    (``ReferenceP2Exterior.reference_pair_supplies_escaping_exchange,
      [``L0OriginalMinimumSupply.original_trapped_class_supplies_essential_escaping_exchange,
       ``ReferenceP2Exterior.proper_exterior_exists,
       ``ReferenceP2Exterior.every_actual_class_trapped])]
  let forbidden : List Name := [
    `sorryAx, `Lean.ofReduceBool, `FourColor.reducible_all,
    `FourColor.fourColorTheorem, `FourColor.fourColorTheorem_of_checks,
    `FourColor.redpartSound_theRedpart, `FourColor.reducibility,
    `FourColor.theConfigs, `FourColor.theQuizTree,
    `FourColor.CompositionalComplete, `FourColor.Orbit9Assembly,
    `FourColor.P2ConditionalCatalogue, `FourColor.P2Replay62Complete,
    `FourColor.Bulk,
    `Mettapedia.GraphTheory.FourColor.WheelRepairData,
    `Mettapedia.GraphTheory.FourColor.ExceptionalRepairData]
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
        if forbidden.any (·.isPrefixOf name) ||
            name.toString.startsWith "FourColor.reducible_block_" then
          throwError m!"Forbidden dependency in {root}: {name}"
        if let some info := env.find? name then
          todo := info.getUsedConstantsAsSet.toList ++ todo
    for name in required do
      unless seen.contains name do
        throwError m!"Missing load-bearing dependency in {root}: {name}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
  logInfo m!"Reference rotation interpretation: {roots.length} roots; \
    {all.toList.length} declarations; standard axioms only. The identical \
    reference darts and face permutation supply an actual spherical cubic \
    map, exact face lengths and strict descent. An actual adjacent pair \
    supplies the complete literal six-port exterior, joint starting fields \
    and the existing essential escaping exchange. No \
    configuration certificate, bulk repair data or complete Four Colour \
    theorem is used. The missing escaping-exchange progress implication \
    and P2 selection remain unproved."
