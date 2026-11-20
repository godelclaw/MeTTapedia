import MettapediaFourColor.OriginalSparseSaturatedFrontier
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.FiveRimOpenBoundary.interior_boundary,
    ``FourColor.FiveRimOpenBoundary.consecutive_free,
    ``FourColor.FiveRimOpenBoundary.connected,
    ``FourColor.MatchedWheelOffCoreFrame.upper,
    ``FourColor.MatchedWheelOffCoreFrame.remote_minimum,
    ``FourColor.FiveRimTwelveBudget.source_eighteen,
    ``FourColor.FiveRimTwelveContinuation.supplied,
    ``FourColor.NativeTightTwelveContinuation.supplied,
    ``FourColor.NativeSparseSaturatedFrontier.supplied,
    ``FourColor.NativeSparseSaturatedFrontier.remaining_cases,
    ``FourColor.NativeSparseSaturatedFrontier.not_tight,
    ``FourColor.OriginalSparseSaturatedFrontier.supplied]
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
    `Mettapedia.GraphTheory.FourColor.L0NativeTwoFaceRepair]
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
    if root == ``FourColor.FiveRimTwelveContinuation.supplied then
      for required in [``FourColor.FiveRimOpenBoundary.connected,
        ``FourColor.MatchedWheelFacialNormalization.supplied,
        ``FourColor.MatchedWheelFacialNormalization.strict_darts,
        ``FourColor.MatchedWheelFacialNormalization.reconstruct,
        ``FourColor.MatchedWheelOffCoreFrame.upper,
        ``FourColor.MatchedWheelOffCoreFrame.remote_minimum,
        ``FourColor.FiveRimTwelveBudget.source_eighteen,
        ``FourColor.MatchedWheelOddBudget.joint_budget,
        ``FourColor.MatchedWheelFreeIncidence.native_low,
        ``FourColor.NativeSimpleNormalization.normalize] do
        unless seen.contains required do
          throwError m!"Missing admitted native wheel operation: {required}"
    if root == ``FourColor.NativeTightTwelveContinuation.supplied then
      for required in [``FourColor.FiveRimTwelveContinuation.supplied,
        ``FourColor.NativeEarBatch.strict,
        ``FourColor.NativeTightEarBatch.supplied,
        ``FourColor.NativeSimpleRealization.sphere] do
        unless seen.contains required do
          throwError m!"Missing actual strict ear/wheel composite: {required}"
    if root == ``FourColor.OriginalSparseSaturatedFrontier.supplied then
      for required in [``FourColor.OriginalWheelSimpleEntry.supplied,
        ``FourColor.NativeSparseSaturatedFrontier.supplied,
        ``FourColor.NativeTightTwelveContinuation.supplied,
        ``FourColor.OriginalWheelNativeDomain.reconstruct] do
        unless seen.contains required do
          throwError m!"Missing actual original-source consumer: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Native tight twelve-wheel continuation: {roots.length} roots; \
    {all.toList.length} declarations. Standard axioms only. Actual annular \
    geometry, connected boundary, planar normalization, resource bounds, \
    strict source/native descent and complete joint reconstruction are consumed. \
    Original sources leave only sparse saturated ear counts one through five. \
    Both recursive hypotheses and independent small source bases remain open."
