import MettapediaFourColor.OriginalSingleSixEarFrontier
import Lean.Util.CollectAxioms

/-! Audit of uniform odd-fan admission and actual original-source consumers. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let geometric := [``FourColor.SingleExtraPortSeparation.Reading.separation,
    ``FourColor.OddSingleSixPorts.reading,
    ``FourColor.OddSingleSixPorts.separation,
    ``FourColor.OddSingleSixRecognition.independent,
    ``FourColor.OddSingleSixRecognition.tip_star,
    ``FourColor.OddSingleSixModel.iso,
    ``FourColor.ClosedFanUniformConnected.connected,
    ``FourColor.OddSingleSixNative.connected,
    ``FourColor.OddSingleSixNative.planar_and_faithful,
    ``FourColor.OddSingleSixNative.strict_darts,
    ``FourColor.OddSingleSixNative.colourable_of_source,
    ``FourColor.OddSingleSixNormalization.supplied,
    ``FourColor.OddSingleSixNormalization.reconstruct,
    ``FourColor.OddSingleSixPentagons.remaining_bound,
    ``FourColor.OddSingleSixDegreeBounds.upper,
    ``FourColor.OddSingleSixDegreeBounds.remote,
    ``FourColor.OddSingleSixDegreeBounds.away,
    ``FourColor.OddSingleSixTipDegree.two,
    ``FourColor.OddSingleSixTipDegree.low_neighbour,
    ``FourColor.OddSingleSixOddBudget.budget]
  let conditional := [``FourColor.OddSingleSixContinuation.colourable,
    ``FourColor.NativeOddEarSingleSixContinuation.colourable,
    ``FourColor.NativeSingleSixEarFrontier.supplied,
    ``FourColor.OriginalSingleSixEarFrontier.supplied]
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
    unless env.contains root do throwError m!"Missing odd single-six continuation: {root}"
    let mut todo := [root]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let name := todo.head!
      todo := todo.tail!
      if !seen.contains name then
        seen := seen.insert name
        all := all.insert name
        if forbidden.any (·.isPrefixOf name) then
          throwError m!"Forbidden odd single-six continuation dependency in {root}: {name}"
        if geometric.contains root && recursion.any (·.isPrefixOf name) then
          throwError m!"Recursive colouring hidden in odd single-six admission: {root}"
        if root == ``FourColor.NativeOddEarSingleSixContinuation.colourable &&
            ([`FourColor.SixTipFanContinuation, `FourColor.ClosedElevenFan,
              `FourColor.SingleSixOuterDisk.independent_hats].any (·.isPrefixOf name)) then
          throwError m!"Fixed-width theorem hidden in odd fan continuation: {name}"
        if let some declaration := env.find? name then
          todo := declaration.getUsedConstantsAsSet.toList ++ todo
    if root == ``FourColor.NativeOddEarSingleSixContinuation.colourable then
      for required in [``FourColor.OddSingleSixModel.iso,
          ``FourColor.OddSingleSixPorts.separation,
          ``FourColor.ClosedFanUniformConnected.connected,
          ``FourColor.OddSingleSixNative.planar_and_faithful,
          ``FourColor.OddSingleSixDegreeBounds.away,
          ``FourColor.OddSingleSixTipDegree.two,
          ``FourColor.OddSingleSixOddBudget.budget,
          ``FourColor.NativeSimpleNormalization.normalize,
          ``FourColor.ClosedPairedFanQuotient.reconstruct,
          ``FourColor.NativeEarBatch.Form.reconstruct] do
        unless seen.contains required do
          throwError m!"Missing actual odd fan geometry or shared reconstruction: {required}"
      if seen.contains ``FourColor.NativeSourceReturnFrontier.SourceSmaller then
        throwError "Odd native fan unexpectedly uses source induction"
    if root == ``FourColor.OriginalSingleSixEarFrontier.supplied then
      for required in [``FourColor.NativeOddEarSingleSixContinuation.colourable,
          ``FourColor.NativeSingleSixEarFrontier.supplied,
          ``FourColor.OriginalChordlessEarFrontier.supplied,
          ``FourColor.OriginalWheelNativeDomain.reconstruct] do
        unless seen.contains required do
          throwError m!"Missing original odd fan consumer: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected odd single-six continuation axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Odd single-six continuation: {roots.length} roots, {all.toList.length} declarations. \
    Standard axioms only. Arbitrary odd single-six wheels supply actual \
    ordered components, independent hats, whole-graph recognition, connected \
    quotient geometry and complete shared reconstruction. Widths seven, nine \
    and eleven supply admitted strict children. Source-derived one/three-ear \
    single-six branches close under explicit native induction. Remaining odd \
    rims are all-five or have two six-neighbours; even rims have two. Full \
    native/source induction and independent small original sources remain open."

#check FourColor.OddSingleSixContinuation.colourable
#check FourColor.NativeOddEarSingleSixContinuation.colourable
#check FourColor.OriginalSingleSixEarFrontier.supplied
