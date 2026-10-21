import MettapediaFourColor.ThetaWheelCarrierRepair
import MettapediaFourColor.ThetaWheelFiveSevenExample
import MettapediaFourColor.ThetaWheelSevenSevenExample
import MettapediaFourColor.ThetaWheelChordObstruction
import MettapediaFourColor.ThetaWheelSuccessiveExample
import MettapediaFourColor.ThetaWheelBandBridge
import MettapediaFourColor.ThetaWheelSupplyObstruction
import MettapediaFourColor.ThetaWheelCoverageObstruction
import Lean.Util.CollectAxioms

/-!
# Dependency audit for coupled-rim repair and its physical controls

The uniform reconstruction, planar smaller carrier, inhabited spherical
consumers and actual cross-hat obstructions are checked independently of
reference noncolourability and the completed Four Colour theorem. The
obstruction concerns the nine declared witness-preserving operations,
not all possible recolouring or decomposition strategies.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.ThetaWheelListRepair.repair,
    ``FourColor.SingleClusterQuotient.colouringOfField,
    ``FourColor.SingleClusterCarrier.rank,
    ``FourColor.SingleClusterCarrier.planar_and_faithful,
    ``FourColor.ThetaWheelOccurrence.Data.strict_darts,
    ``FourColor.ThetaWheelJointRepair.repair_core,
    ``FourColor.ThetaWheelJointRepair.reconstruct,
    ``FourColor.ThetaWheelCarrierRepair.reconstruct,
    ``FourColor.ThetaWheelCarrierRepair.smaller_admissible,
    ``FourColor.ThetaWheelFiveSevenExample.sphere,
    ``FourColor.ThetaWheelFiveSevenExample.geometric_domain,
    ``FourColor.ThetaWheelFiveSevenExample.reconstructs,
    ``FourColor.ThetaWheelFiveSevenExample.native_reduction,
    ``FourColor.ThetaWheelFiveSevenExample.no_matched_profile,
    ``FourColor.ThetaWheelSevenSevenExample.sphere,
    ``FourColor.ThetaWheelSevenSevenExample.geometric_domain,
    ``FourColor.ThetaWheelSevenSevenExample.reconstructs,
    ``FourColor.ThetaWheelSevenSevenExample.native_reduction,
    ``FourColor.ThetaWheelSevenSevenExample.no_matched_profile,
    ``FourColor.ThetaWheelChordObstruction.modes_complete,
    ``FourColor.ThetaWheelChordObstruction.actual_field,
    ``FourColor.ThetaWheelChordObstruction.no_unchanged_reconstruction,
    ``FourColor.ThetaWheelChordObstruction.geometric_domain,
    ``FourColor.ThetaWheelChordObstruction.degree_domain,
    ``FourColor.ThetaWheelChordObstruction.planar_smaller,
    ``FourColor.ThetaWheelSuccessiveExample.sourceIso,
    ``FourColor.ThetaWheelSuccessiveExample.two_step_reconstruct,
    ``FourColor.ThetaWheelSuccessiveExample.native_reduction,
    ``FourColor.ThetaWheelSuccessiveExample.actual_dart_descent,
    ``FourColor.ThetaWheelSuccessiveExample.new_degree_three,
    ``FourColor.AlternatingAnnularBand.colouring,
    ``FourColor.AlternatingAnnularBand.colouring_add_two,
    ``FourColor.AlternatingAnnularBand.unbounded,
    ``FourColor.ThetaWheelBandBridge.sourceIso,
    ``FourColor.ThetaWheelBandBridge.original_coloured,
    ``FourColor.ThetaWheelSupplyObstruction.sphere,
    ``FourColor.ThetaWheelSupplyObstruction.geometric_domain,
    ``FourColor.ThetaWheelSupplyObstruction.degree_domain,
    ``FourColor.ThetaWheelSupplyObstruction.no_even_profile,
    ``FourColor.ThetaWheelSupplyObstruction.no_paired_rims,
    ``FourColor.ThetaWheelCoverageObstruction.no_even_primitive,
    ``FourColor.ThetaWheelCoverageObstruction.no_overlap_network,
    ``FourColor.ThetaWheelCoverageObstruction.no_starting_form]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.Bulk,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.WheelComplete,
    `FourColor.P2Replay62, `FourColor.DiamondProfileData,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `FourColor.check_reducible_valid, `FourColor.check_reducible_valid_num,
    `FourColor.check_reducible_valid_at, `FourColor.reducible_all,
    `FourColor.MinimalExceptionalEmbedding, `FourColor.ReferenceEvenWheelExclusion,
    `FourColor.ReferenceJointWheelExclusion,
    `FourColor.Hypermap.MinimalCounterExample,
    (Name.str `Mettapedia.GraphTheory.FourColor.GoertzelV24TwoEdgeCutMinimality
      "GraphBackedVertexMinimalTaitCounterexample")]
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
          throwError m!"Forbidden constructive dependency in {root}: {name}"
        if let some info := env.find? name then
          todo := info.getUsedConstantsAsSet.toList ++ todo
    if root == ``FourColor.ThetaWheelCarrierRepair.reconstruct then
      for required in [``FourColor.ThetaWheelListRepair.repair,
          ``FourColor.ThetaWheelJointRepair.reconstruct,
          ``FourColor.SingleClusterCarrier.planar_and_faithful,
          ``FourColor.QuotientDartColoring.coloring_dart] do
        unless seen.contains required do
          throwError m!"Missing actual coupled reconstruction in {root}: {required}"
    if root == ``FourColor.ThetaWheelCarrierRepair.smaller_admissible then
      unless seen.contains ``FourColor.ThetaWheelOccurrence.Data.strict_darts do
        throwError "Missing actual dart descent"
    if root == ``FourColor.ThetaWheelChordObstruction.no_unchanged_reconstruction then
      for required in [``FourColor.ThetaWheelChordObstruction.obstruction,
          ``FourColor.ThetaWheelChordObstruction.actual_field,
          ``FourColor.SingleClusterQuotient.colouringOfField] do
        unless seen.contains required do
          throwError m!"Missing physical obstruction interpretation: {required}"
    if root == ``FourColor.ThetaWheelSuccessiveExample.two_step_reconstruct then
      for required in [``FourColor.ThetaWheelSuccessiveExample.sourceIso,
          ``FourColor.ThetaWheelJointRepair.reconstruct] do
        unless seen.contains required do
          throwError m!"Missing actual successive reconstruction: {required}"
    if root == ``FourColor.ThetaWheelBandBridge.original_coloured then
      for required in [``FourColor.AlternatingAnnularBand.colouring,
          ``FourColor.ThetaWheelBandBridge.sourceIso,
          ``FourColor.ThetaWheelSuccessiveExample.two_step_reconstruct] do
        unless seen.contains required do
          throwError m!"Missing constructive annular base or actual repeated repair: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Coupled rims: {roots.length} roots; {all.toList.length} declarations. \
    Standard axioms only; no complete theorem, reference noncolourability or original certificate."
