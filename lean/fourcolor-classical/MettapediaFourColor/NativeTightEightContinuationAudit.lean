import MettapediaFourColor.NativeSimpleEightFrontier
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [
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
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Native four-ear wheel continuation: {roots.length} roots; \
    {all.toList.length} declarations. Standard axioms only. Hub-local \
    five-cycle fillings supply the actual exceptional wheel. Joint \
    reconstruction, strict original dart descent and a supplied odd \
    budget close the four-ear branch under explicit Smaller induction. \
    Remaining tight fringes have five or six ears. Sparse continuation, \
    full recursive invariant transport and source terminals remain open."
