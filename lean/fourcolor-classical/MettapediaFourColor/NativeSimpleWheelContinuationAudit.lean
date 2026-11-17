import MettapediaFourColor.NativeSimpleContinuationFrontier
import MettapediaFourColor.OriginalWheelSimpleEntry
import MettapediaFourColor.NativeSimpleTriangleCaps
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [
    ``FourColor.NativeSimpleCore.away_of_simple,
    ``FourColor.NativeSimpleCore.simple_of_core,
    ``FourColor.NativeSimpleCore.transport,
    ``FourColor.NativeSimpleRestriction.away,
    ``FourColor.NativeSimpleRestriction.deleted,
    ``FourColor.NativeQuotientSimpleCore.supplied,
    ``FourColor.CoreWheelSimpleAway.supplied,
    ``FourColor.NativeSimpleMoves.three,
    ``FourColor.NativeSimpleMoves.three_core,
    ``FourColor.NativeSimpleMoves.two,
    ``FourColor.NativeSimpleMoves.two_core,
    ``FourColor.NativeSimpleMoves.four,
    ``FourColor.NativeSimpleMoves.face_side,
    ``FourColor.NativeSimpleNormalization.selected,
    ``FourColor.NativeSimpleNormalization.normalize,
    ``FourColor.NativeSimpleAdaptiveCap.normalized,
    ``FourColor.NativeSimpleTriangleCaps.normalized,
    ``FourColor.NativeSimpleTriangleCaps.paired,
    ``FourColor.OriginalWheelSimpleEntry.supplied,
    ``FourColor.NativeSimpleRealization.dartEquiv,
    ``FourColor.NativeSimpleRealization.edge,
    ``FourColor.NativeSimpleRealization.vertex,
    ``FourColor.NativeSimpleRealization.face,
    ``FourColor.NativeSimpleRealization.degree,
    ``FourColor.NativeSimpleRealization.sphere,
    ``FourColor.NativeSimpleEarBatch.away,
    ``FourColor.NativeSimpleEarBatch.tight,
    ``FourColor.MatchedWheelFacialNormalization.supplied,
    ``FourColor.MatchedWheelFacialNormalization.strict_darts,
    ``FourColor.MatchedWheelFacialNormalization.reconstruct,
    ``FourColor.NativeTightSixWheelSupply.supplied,
    ``FourColor.MatchedWheelFacialCounts.outside_digon_free,
    ``FourColor.MatchedWheelFacialCounts.no_free_digons,
    ``FourColor.MatchedWheelFacialCounts.star_count,
    ``FourColor.MatchedWheelFacialCounts.partition,
    ``FourColor.MatchedWheelFacialCounts.degree_balance,
    ``FourColor.MatchedWheelFacialCounts.outside_exact,
    ``FourColor.MatchedWheelFreeIncidence.guards,
    ``FourColor.MatchedWheelFreeIncidence.opposite_returns,
    ``FourColor.MatchedWheelFreeIncidence.free_digons_at_least_two,
    ``FourColor.MatchedWheelFreeIncidence.native_low,
    ``FourColor.MatchedWheelNativeFrame.labels,
    ``FourColor.MatchedWheelNativeFrame.projected_upper,
    ``FourColor.MatchedWheelNativeFrame.remote_exact,
    ``FourColor.MatchedWheelNativeFrame.frame,
    ``FourColor.MatchedWheelNativeFrame.away,
    ``FourColor.MatchedWheelOddBudget.original_injective,
    ``FourColor.MatchedWheelOddBudget.remaining_bound,
    ``FourColor.MatchedWheelOddBudget.removed_petals,
    ``FourColor.MatchedWheelOddBudget.joint_budget,
    ``FourColor.MatchedWheelOddBudget.source_twelve,
    ``FourColor.NativeTightSixContinuation.supplied,
    ``FourColor.NativeSimpleContinuationFrontier.supplied]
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
    if root == ``FourColor.NativeTightSixContinuation.supplied then
      for required in [
        ``FourColor.NativeEarBatch.supplied,
        ``FourColor.NativeEarBatch.prepend,
        ``FourColor.NativeEarBatch.strict,
        ``FourColor.NativeSimpleEarBatch.tight,
        ``FourColor.NativeSimpleRealization.sphere,
        ``FourColor.NativeFiveSixColouringAlternative.colourable_or_filled,
        ``FourColor.GeometricMatchedWheel.occurrence,
        ``FourColor.GeometricWheelOpenBoundary.occurrence_boundary,
        ``FourColor.MatchedWheelFacialNormalization.supplied,
        ``FourColor.MatchedWheelFacialNormalization.strict_darts,
        ``FourColor.MatchedWheelFacialNormalization.reconstruct,
        ``FourColor.MatchedWheelFreeIncidence.native_low,
        ``FourColor.MatchedWheelOddBudget.joint_budget,
        ``FourColor.MatchedWheelNativeFrame.away,
        ``FourColor.NativeSimpleNormalization.normalize,
        ``FourColor.NativeTwoNormalization.size_le] do
        unless seen.contains required do
          throwError m!"Missing actual composite wheel dependency: {required}"
    if root == ``FourColor.OriginalWheelSimpleEntry.supplied then
      unless seen.contains ``FourColor.CoreWheelSimpleAway.supplied do
        throwError "Original entry did not supply the off-core simplicity invariant"
    if root == ``FourColor.NativeSimpleContinuationFrontier.supplied then
      for required in [``FourColor.NativeContinuationFrontier.supplied,
        ``FourColor.NativeTightSixContinuation.supplied] do
        unless seen.contains required do
          throwError m!"Missing geometric continuation consumer: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Native joint ear/wheel continuation: {roots.length} roots; \
    {all.toList.length} declarations. Standard axioms only. Original edge \
    ancestry supplies off-core simplicity. Actual joint deletion and matched \
    wheel reduction close the tight three-ear case under explicit strict \
    smaller-map induction. The quotient has a supplied low fringe and a \
    joint odd budget. Tight four-to-six-ear and sparse cases, full invariant \
    preservation and original terminal coverage remain open."
