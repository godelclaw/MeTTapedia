import MettapediaFourColor.NativeSingleEarFrontier
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [
    ``FourColor.NativeSingleEarRebase.supplied,
    ``FourColor.NativeSingleEarFrontier.supplied,
    ``FourColor.NativeSingleEarFrontier.remaining_cases,
    ``FourColor.NativeThreeStarOddBudget.unpaid_budget,
    ``FourColor.NativeReserveThreeContinuation.low_survives,
    ``FourColor.NativeReserveThreeContinuation.normalized,
    ``FourColor.NativeReserveEarContinuation.supplied,
    ``FourColor.NativeReserveEarFrontier.supplied,
    ``FourColor.LocalWheelDomain.ofGlobal,
    ``FourColor.LocalWheelIndependentHats.independent,
    ``FourColor.LocalWheelIndependentHats.retained_independent,
    ``FourColor.LocalMatchedWheel.occurrence,
    ``FourColor.LocalMatchedWheel.paired_free,
    ``FourColor.LocalWheelHatPaths.free_reachable,
    ``FourColor.LocalWheelOpenBoundary.connected,
    ``FourColor.LocalWheelOpenBoundary.occurrence_boundary,
    ``FourColor.MatchedWheelLocalFrame.upper,
    ``FourColor.MatchedWheelLocalFrame.frame,
    ``FourColor.NativeTightEightCutGeometry.profile,
    ``FourColor.NativeTightEightWheelSupply.supplied,
    ``FourColor.NativeTightEightContinuation.supplied,
    ``FourColor.NativeSimpleEightFrontier.supplied,
    ``FourColor.NativeOctavalentExactBudget.perimeter,
    ``FourColor.NativeOctavalentLocalFilling.supplied,
    ``FourColor.NativeTightEightCutGeometry.five_filling,
    ``FourColor.MatchedWheelOddBudget.joint_budget,
    ``FourColor.MatchedWheelFreeIncidence.native_low,
    ``FourColor.NativeSimpleNormalization.normalize]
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
    if root == ``FourColor.NativeTightEightWheelSupply.supplied then
      for required in [``FourColor.NativeTightEightCutGeometry.five_filling,
        ``FourColor.LocalMatchedWheel.occurrence,
        ``FourColor.LocalWheelOpenBoundary.occurrence_boundary,
        ``FourColor.MatchedWheelFacialNormalization.supplied,
        ``FourColor.MatchedWheelFacialNormalization.reconstruct,
        ``FourColor.MatchedWheelFacialNormalization.strict_darts,
        ``FourColor.NativeEarBatch.strict] do
        unless seen.contains required do
          throwError m!"Missing actual exceptional-wheel dependency: {required}"
    if root == ``FourColor.NativeTightEightContinuation.supplied then
      for required in [``FourColor.NativeTightEightWheelSupply.supplied,
        ``FourColor.MatchedWheelLocalFrame.frame,
        ``FourColor.MatchedWheelOddBudget.joint_budget,
        ``FourColor.MatchedWheelFreeIncidence.native_low,
        ``FourColor.NativeSimpleNormalization.normalize] do
        unless seen.contains required do
          throwError m!"Missing actual four-ear continuation dependency: {required}"
      if seen.contains ``FourColor.NativeFiveSixDual.cyclic_five then
        throwError "The exceptional source must not use the old global five/six geometry"
    if root == ``FourColor.NativeSimpleEightFrontier.supplied then
      for required in [``FourColor.NativeTightEightContinuation.supplied,
        ``FourColor.NativeTightSixContinuation.supplied] do
        unless seen.contains required do
          throwError m!"Missing actual frontier consumer: {required}"
    if root == ``FourColor.NativeReserveEarContinuation.supplied then
      for required in [``FourColor.NativeReserveThreeContinuation.normalized,
        ``FourColor.NativeReserveThreeContinuation.low_survives,
        ``FourColor.NativeThreeStarOddBudget.unpaid_budget,
        ``FourColor.NativeTwoNormalization.strict_of_steps,
        ``FourColor.NativeThreeStar.reconstruct] do
        unless seen.contains required do
          throwError m!"Missing actual reserve-aware continuation dependency: {required}"
    if root == ``FourColor.NativeReserveEarFrontier.supplied then
      for required in [``FourColor.NativeReserveEarContinuation.supplied,
        ``FourColor.NativeSimpleEightFrontier.supplied] do
        unless seen.contains required do
          throwError m!"Missing actual reserve-aware frontier consumer: {required}"
    if root == ``FourColor.NativeSingleEarRebase.supplied then
      for required in [``FourColor.NativeMarkerBudget.change,
        ``FourColor.NativeFourContinuation.supplied,
        ``FourColor.NativeTwelveOddReduction.paid,
        ``FourColor.NativeHighCoreContinuation.paid_normalized] do
        unless seen.contains required do
          throwError m!"Missing actual single-ear rebasing dependency: {required}"
    if root == ``FourColor.NativeSingleEarFrontier.supplied then
      for required in [``FourColor.NativeSingleEarRebase.supplied,
        ``FourColor.NativeReserveEarFrontier.supplied] do
        unless seen.contains required do
          throwError m!"Missing actual single-ear frontier consumer: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Native reserve and single-ear continuation: {roots.length} roots; \
    {all.toList.length} declarations. Standard axioms only. Actual reserve \
    deletion and geometric rebasing close additional native branches. \
    The remaining frontier has a saturated six-ear tight case, saturated \
    multiple-ear sparse cases, or one ear with core degree six to eight. \
    Smaller remains explicit; universal recursive closure and original \
    source terminals remain open."
