import MettapediaFourColor.OriginalAdjacentTipEarFrontier
import Lean.Util.CollectAxioms

/-! Audit of actual adjacent-tip admission and original-source consumers. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let geometric := [``FourColor.AdjacentTipFanDigons.exterior_triangle,
    ``FourColor.AdjacentTipFanDigons.no_digons,
    ``FourColor.AdjacentTipFanDigons.no_digons_of_remote,
    ``FourColor.StarClusterFacialDegree.face_previous,
    ``FourColor.StarClusterFacialDegree.digon_iff,
    ``FourColor.StarClusterFacialDegree.count,
    ``FourColor.SingleSixAdjacentFanFrame.outside_label,
    ``FourColor.SingleSixAdjacentFanFrame.balance,
    ``FourColor.SingleSixAdjacentFanFrame.upper,
    ``FourColor.SingleSixAdjacentFanFrame.remote,
    ``FourColor.SingleSixAdjacentFanFrame.away,
    ``FourColor.SingleSixAdjacentFanTips.finish_digons,
    ``FourColor.SingleSixAdjacentFanTips.four,
    ``FourColor.SingleSixAdjacentFanTips.low_neighbour,
    ``FourColor.SingleSixAdjacentFanOddBudget.remaining_bound,
    ``FourColor.SingleSixAdjacentFanOddBudget.old_or_free,
    ``FourColor.SingleSixAdjacentFanOddBudget.budget]
  let conditional := [``FourColor.SingleSixAdjacentFanContinuation.normalized_colour,
    ``FourColor.SingleSixAdjacentFanContinuation.colourable,
    ``FourColor.NativeEvenEarSingleSixContinuation.colourable,
    ``FourColor.NativeEvenEarSingleSixFrontier.supplied,
    ``FourColor.OriginalAdjacentTipEarFrontier.supplied]
  let roots := geometric ++ conditional
  let forbidden := [`sorryAx, `Lean.ofReduceBool,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.TriangleChainComplete,
    `FourColor.Bulk, `FourColor.Present, `FourColor.Reduce,
    `FourColor.Configurations, `FourColor.theConfig, `FourColor.theRedpart,
    `FourColor.Discharge, `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `FourColor.P2Replay62, `FourColor.Hypermap.MinimalCounterExample,
    `FourColor.GraphBackedVertexMinimalTaitCounterexample,
    `FourColor.checkCert_sound, `FourColor.check_reducible_valid,
    `FourColor.reducibility, `FourColor.reducible_all]
  let recursion := [`FourColor.NativeTwoSeamContinuation.Smaller,
    `FourColor.NativeSourceReturnFrontier.SourceSmaller]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut all : NameSet := {}
  for root in roots do
    unless env.contains root do throwError m!"Missing adjacent-tip continuation: {root}"
    let mut todo := [root]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let name := todo.head!
      todo := todo.tail!
      if !seen.contains name then
        seen := seen.insert name
        all := all.insert name
        if forbidden.any (·.isPrefixOf name) then
          throwError m!"Forbidden adjacent-tip continuation dependency in {root}: {name}"
        if geometric.contains root && recursion.any (·.isPrefixOf name) then
          throwError m!"Recursive colouring hidden in adjacent-tip admission: {root}"
        if root == ``FourColor.NativeEvenEarSingleSixContinuation.colourable &&
            ([`FourColor.SixTipFanContinuation, `FourColor.FiveRimTwelveContinuation,
              `FourColor.SingleSixOuterDisk.independent_hats].any (·.isPrefixOf name)) then
          throwError m!"Fixed-width theorem hidden in adjacent-tip continuation: {name}"
        if let some declaration := env.find? name then
          todo := declaration.getUsedConstantsAsSet.toList ++ todo
    if root == ``FourColor.NativeEvenEarSingleSixContinuation.colourable then
      for required in [``FourColor.SingleSixAdjacentFanSupply.occurrence,
          ``FourColor.SingleSixAdjacentFanConnected.connected,
          ``FourColor.SingleSixAdjacentFanFrame.upper,
          ``FourColor.SingleSixAdjacentFanFrame.remote,
          ``FourColor.SingleSixAdjacentFanFrame.away,
          ``FourColor.SingleSixAdjacentFanTips.four,
          ``FourColor.SingleSixAdjacentFanOddBudget.budget,
          ``FourColor.NativeSimpleNormalization.normalize,
          ``FourColor.SingleSixAdjacentFanNormalization.reconstruct,
          ``FourColor.NativeEarBatch.Form.reconstruct] do
        unless seen.contains required do
          throwError m!"Missing actual adjacent-tip geometry or reconstruction: {required}"
      if seen.contains ``FourColor.NativeSourceReturnFrontier.SourceSmaller then
        throwError "Adjacent-tip native continuation unexpectedly uses source induction"
    if root == ``FourColor.OriginalAdjacentTipEarFrontier.supplied then
      for required in [``FourColor.NativeEvenEarSingleSixContinuation.colourable,
          ``FourColor.NativeEvenEarSingleSixFrontier.supplied,
          ``FourColor.OriginalChordlessEarFrontier.supplied,
          ``FourColor.OriginalWheelNativeDomain.reconstruct] do
        unless seen.contains required do
          throwError m!"Missing original-source adjacent-tip consumer: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected adjacent-tip continuation axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Adjacent-tip continuation: {roots.length} roots, {all.toList.length} declarations. \
    Standard axioms only. Actual even single-six wheels have a supplied planar \
    quotient, full shared reconstruction and exact six-tip degree four. \
    The child odd budget is m+10; core degrees six/eight/ten are admitted. \
    Actual even two/four-ear native and original-source branches with one \
    six-valent rim neighbour close under explicit strict induction. Every \
    remaining even branch has two distinct six-valent rim neighbours. \
    Mixed profiles, full native/source induction and independent original \
    small sources remain open."

#check FourColor.SingleSixAdjacentFanOddBudget.budget
#check FourColor.NativeEvenEarSingleSixContinuation.colourable
#check FourColor.OriginalAdjacentTipEarFrontier.supplied
