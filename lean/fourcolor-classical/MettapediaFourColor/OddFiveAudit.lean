import MettapediaFourColor.OriginalMixedEarFrontier
import Lean.Util.CollectAxioms

/-! Audit of uniform odd all-five admission and actual original-source consumers. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let geometric := [``FourColor.OddFivePorts.independent,
    ``FourColor.OddFivePorts.tip_edge,
    ``FourColor.OddFivePorts.last_edge,
    ``FourColor.OddFivePorts.tip_star,
    ``FourColor.OddFiveModel.iso,
    ``FourColor.RetainedHatUniformConnected.connected,
    ``FourColor.OddFiveNative.connected,
    ``FourColor.OddFiveNative.planar_and_faithful,
    ``FourColor.OddFiveNative.strict_darts,
    ``FourColor.OddFiveNative.colourable_of_source,
    ``FourColor.OddFiveNormalization.supplied,
    ``FourColor.OddFiveNormalization.reconstruct,
    ``FourColor.OddFivePentagons.remaining_bound,
    ``FourColor.OddFiveDegreeBounds.upper,
    ``FourColor.OddFiveDegreeBounds.remote,
    ``FourColor.OddFiveDegreeBounds.away,
    ``FourColor.OddFiveLowVertex.low_neighbour,
    ``FourColor.OddFiveOddBudget.budget]
  let conditional := [``FourColor.OddFiveContinuation.colourable,
    ``FourColor.NativeOddEarWheelContinuation.colourable,
    ``FourColor.NativeMixedEarFrontier.supplied,
    ``FourColor.OriginalMixedEarFrontier.supplied]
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
    unless env.contains root do throwError m!"Missing odd all-five continuation: {root}"
    let mut todo := [root]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let name := todo.head!
      todo := todo.tail!
      if !seen.contains name then
        seen := seen.insert name
        all := all.insert name
        if forbidden.any (·.isPrefixOf name) then
          throwError m!"Forbidden odd all-five continuation dependency in {root}: {name}"
        if geometric.contains root && recursion.any (·.isPrefixOf name) then
          throwError m!"Recursive colouring hidden in odd all-five admission: {root}"
        if root == ``FourColor.NativeOddEarWheelContinuation.colourable &&
            ([`FourColor.SixTipFanContinuation, `FourColor.ClosedElevenFan,
              `FourColor.SingleSixOuterDisk.independent_hats].any (·.isPrefixOf name)) then
          throwError m!"Fixed-width theorem hidden in odd fan continuation: {name}"
        if let some declaration := env.find? name then
          todo := declaration.getUsedConstantsAsSet.toList ++ todo
    if root == ``FourColor.NativeOddEarWheelContinuation.colourable then
      for required in [``FourColor.OddFiveModel.iso,
          ``FourColor.OddFivePorts.tip_edge,
          ``FourColor.OddFivePorts.last_edge,
          ``FourColor.OddFivePorts.tip_star,
          ``FourColor.RetainedHatUniformConnected.connected,
          ``FourColor.OddFiveNative.planar_and_faithful,
          ``FourColor.OddFiveDegreeBounds.away,
          ``FourColor.OddFiveLowVertex.low_neighbour,
          ``FourColor.OddFiveOddBudget.budget,
          ``FourColor.NativeSimpleNormalization.normalize,
          ``FourColor.ClosedFanRetainedHatQuotient.reconstruct,
          ``FourColor.NativeEarBatch.Form.reconstruct] do
        unless seen.contains required do
          throwError m!"Missing actual odd fan geometry or shared reconstruction: {required}"
      if seen.contains ``FourColor.NativeSourceReturnFrontier.SourceSmaller then
        throwError "Odd native fan unexpectedly uses source induction"
    if root == ``FourColor.OriginalMixedEarFrontier.supplied then
      for required in [``FourColor.NativeOddEarWheelContinuation.colourable,
          ``FourColor.NativeMixedEarFrontier.supplied,
          ``FourColor.OriginalChordlessEarFrontier.supplied,
          ``FourColor.OriginalWheelNativeDomain.reconstruct] do
        unless seen.contains required do
          throwError m!"Missing original odd fan consumer: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected odd all-five continuation axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Odd all-five continuation: {roots.length} roots, {all.toList.length} declarations. \
    Standard axioms only. Arbitrary odd all-five wheels supply independent \
    selected hats, retained closing edges, whole-graph recognition, connected \
    quotient geometry and complete shared reconstruction. Widths seven, nine \
    and eleven supply admitted strict children. Actual odd all-five ear \
    branches close under explicit native induction. Every remaining ear rim \
    has two distinct six-valent neighbours. Full native/source induction \
    and independent small original sources remain open."


#check FourColor.OddFiveContinuation.colourable
#check FourColor.NativeOddEarWheelContinuation.colourable
#check FourColor.OriginalMixedEarFrontier.supplied
