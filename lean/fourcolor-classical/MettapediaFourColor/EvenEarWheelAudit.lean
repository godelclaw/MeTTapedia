import MettapediaFourColor.OriginalEvenEarWheelFrontier
import Lean.Util.CollectAxioms

/-! Audit of uniform even all-five wheel geometry and actual source continuation. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let geometric := [``FourColor.EvenWheelAlternatingPorts.toggle,
    ``FourColor.EvenWheelAlternatingPorts.partition,
    ``FourColor.EvenWheelAlternatingPorts.nonadjacent,
    ``FourColor.EvenWheelAlternatingPorts.free_odd,
    ``FourColor.FiveRimMatchedWheel.independent,
    ``FourColor.FiveRimMatchedWheel.occurrence,
    ``FourColor.FiveRimMatchedWheel.free_card,
    ``FourColor.FiveRimMatchedWheel.strict_retained_darts,
    ``FourColor.FiveRimMatchedWheel.reconstruct,
    ``FourColor.FiveRimMatchedOpenBoundary.connected,
    ``FourColor.FiveRimEvenBudget.source_odd]
  let conditional := [``FourColor.FiveRimEvenContinuation.colourable,
    ``FourColor.NativeEvenEarWheelContinuation.colourable,
    ``FourColor.NativeEvenEarWheelFrontier.supplied,
    ``FourColor.OriginalEvenEarWheelFrontier.supplied]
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
  let fixedWidth := [`FourColor.FiveRimTwelveWheel,
    `FourColor.FiveRimOpenBoundary, `FourColor.FiveRimTwelveContinuation]
  let recursion := [`FourColor.NativeTwoSeamContinuation.Smaller,
    `FourColor.NativeSourceReturnFrontier.SourceSmaller]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut all : NameSet := {}
  for root in roots do
    unless env.contains root do throwError m!"Missing even wheel theorem: {root}"
    let mut todo := [root]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let name := todo.head!
      todo := todo.tail!
      if !seen.contains name then
        seen := seen.insert name
        all := all.insert name
        if forbidden.any (·.isPrefixOf name) then
          throwError m!"Forbidden even wheel dependency in {root}: {name}"
        if geometric.contains root && recursion.any (·.isPrefixOf name) then
          throwError m!"Recursive colouring hidden in even wheel geometry: {root}"
        if root != ``FourColor.OriginalEvenEarWheelFrontier.supplied &&
            fixedWidth.any (·.isPrefixOf name) then
          throwError m!"Fixed-width proof hidden in uniform even wheel: {root}: {name}"
        if let some declaration := env.find? name then
          todo := declaration.getUsedConstantsAsSet.toList ++ todo
    if root == ``FourColor.NativeEvenEarWheelContinuation.colourable then
      for required in [``FourColor.FiveRimMatchedWheel.occurrence,
          ``FourColor.FiveRimMatchedOpenBoundary.connected,
          ``FourColor.FiveRimEvenBudget.source_odd,
          ``FourColor.FiveRimEvenContinuation.colourable,
          ``FourColor.MatchedWheelFacialNormalization.reconstruct,
          ``FourColor.MatchedWheelOffCoreFrame.upper,
          ``FourColor.MatchedWheelOffCoreFrame.remote_minimum,
          ``FourColor.MatchedWheelFreeIncidence.native_low,
          ``FourColor.NativeSimpleNormalization.normalize,
          ``FourColor.NativeEarBatch.Form.reconstruct] do
        unless seen.contains required do
          throwError m!"Missing actual even wheel geometry or reconstruction: {required}"
      if seen.contains ``FourColor.NativeSourceReturnFrontier.SourceSmaller then
        throwError "Even native wheel unexpectedly uses source induction"
    if root == ``FourColor.OriginalEvenEarWheelFrontier.supplied then
      for required in [``FourColor.NativeEvenEarWheelContinuation.colourable,
          ``FourColor.NativeEvenEarWheelFrontier.supplied,
          ``FourColor.OriginalChordlessEarFrontier.supplied,
          ``FourColor.OriginalWheelNativeDomain.reconstruct] do
        unless seen.contains required do
          throwError m!"Missing original even wheel consumer: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected even wheel axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Even ear wheel continuation: {roots.length} roots, {all.toList.length} declarations. \
    Standard axioms only. Uniform occurrence and connected boundary at every \
    even width at least six; widths up to twelve supply admitted strict native \
    children and complete parent reconstruction. Original even two/four-ear \
    all-five rim branches are consumed. Mixed rims, full native/source \
    induction and independent small original sources remain open."
