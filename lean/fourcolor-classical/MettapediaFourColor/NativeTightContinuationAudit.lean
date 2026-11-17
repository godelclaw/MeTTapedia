import MettapediaFourColor.NativeContinuationFrontier
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [
    ``FourColor.NativeSharedEarContinuation.normalized,
    ``FourColor.NativeSharedEarContinuation.supplied,
    ``FourColor.NativeTightEarPacking.marked_card,
    ``FourColor.NativeTightEarPacking.core_degree,
    ``FourColor.NativeTightEarPacking.partition,
    ``FourColor.NativeTightEarPacking.third_marked,
    ``FourColor.NativeTightEarPacking.second_six,
    ``FourColor.NativeTightEarInterface.connector_edge,
    ``FourColor.NativeTightEarInterface.connector_six,
    ``FourColor.NativeTightEarInterface.covered,
    ``FourColor.NativeTightEarInterface.shared_colourable,
    ``FourColor.NativeTightEarInterface.supplied,
    ``FourColor.NativeTightEarInterface.colourable_or_simple,
    ``FourColor.NativeMarkerBudget.change,
    ``FourColor.NativeMarkerBudget.even_change,
    ``FourColor.NativeMarkerBudget.unique_low_frame,
    ``FourColor.NativeSmallTwoEarContinuation.core_value,
    ``FourColor.NativeSmallTwoEarContinuation.odd_budget,
    ``FourColor.NativeSmallTwoEarContinuation.separated_colourable,
    ``FourColor.NativeSmallTightContinuation.one,
    ``FourColor.NativeSmallTightContinuation.two,
    ``FourColor.NativeContinuationFrontier.pair_colourable,
    ``FourColor.NativeContinuationFrontier.supplied]
  let forbidden := [`sorryAx, `Lean.ofReduceBool,
    `FourColor.NativeCoreCurvature.supplied_low,
    `FourColor.CoreFringeCurvature.supplied_low,
    `FourColor.CoreFringeCurvature.spherical_supplier,
    `FourColor.Bulk, `FourColor.Present, `FourColor.Configurations,
    `FourColor.theConfig, `FourColor.theRedpart, `FourColor.Discharge,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.TriangleChainComplete,
    `FourColor.P2Replay62, `FourColor.WheelComplete,
    `FourColor.DiamondProfileData, `FourColor.WheelRepairData,
    `FourColor.ExceptionalRepairData, `FourColor.NativePentacapReduction,
    `FourColor.check_reducible_valid, `FourColor.check_reducible_valid_num,
    `FourColor.check_reducible_valid_at,
    `FourColor.Hypermap.MinimalCounterExample, `FourColor.MinimalExceptionalEmbedding,
    `FourColor.ReferenceEvenWheelExclusion, `FourColor.ReferenceSixStarSupply,
    `Mettapedia.GraphTheory.FourColor.L0TwoFaceMinimumRepair,
    `Mettapedia.GraphTheory.FourColor.L0NativeTwoFaceRepair,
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
          throwError m!"Forbidden dependency in {root}: {name}"
        if let some info := env.find? name then
          todo := info.getUsedConstantsAsSet.toList ++ todo
    if root == ``FourColor.NativeContinuationFrontier.supplied then
      for required in [
        ``FourColor.NativeFourContinuation.supplied,
        ``FourColor.NativeSharedEarContinuation.supplied,
        ``FourColor.NativeTightEarPacking.partition,
        ``FourColor.NativeTightEarInterface.supplied,
        ``FourColor.NativeSmallTwoEarContinuation.separated_colourable,
        ``FourColor.NativeSmallTightContinuation.one,
        ``FourColor.NativeSmallTightContinuation.two,
        ``FourColor.NativeTwoEarDeletion.dart_count,
        ``FourColor.NativeTwoEarDeletion.reconstruct,
        ``FourColor.NativeTwoNormalization.strict_of_steps,
        ``FourColor.NativeThreeStar.reconstruct] do
        unless seen.contains required do
          throwError m!"Missing geometric continuation dependency: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Native tight-ear continuation: {roots.length} roots; \
    {all.toList.length} declarations. Standard axioms only. Actual shared \
    connectors and one/two-ear tight packings supply strict smaller native \
    consumers with complete reconstruction. Residual tight packings have \
    three to six ears and an injective core interface; sparse packings have \
    one to five ears and core degree at most sixteen. These residual \
    conditions do not assert colourability or universal source coverage."
