import MettapediaFourColor.OriginalSmallEarTriangleContinuation
import MettapediaFourColor.OriginalChordlessEarFrontier
import MettapediaFourColor.NativeFourEarTips
import Lean.Util.CollectAxioms

/-! Audit of actual low-core triangle supply, admission and source consumers. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let geometric := [``FourColor.NativeTriangleBoundaryOdd.bound,
    ``FourColor.CoreTenTriangleCapAdmission.boundary_control,
    ``FourColor.CoreTenTriangleCapAdmission.odd_budget,
    ``FourColor.CoreTenTriangleCapAdmission.supplied,
    ``FourColor.FlankedTriangleSplit.supplied,
    ``FourColor.WheelChordTriangleSplit.supplied,
    ``FourColor.NativeEarPairCyclicReading.connector_pair,
    ``FourColor.NativeEarPairCyclicReading.lifted_pair,
    ``FourColor.NativeEarPairCyclicReading.paired_indices,
    ``FourColor.NativeFourEarTips.active_card,
    ``FourColor.NativeFourEarTips.active_profile,
    ``FourColor.NativeFourEarTips.budget,
    ``FourColor.NativeFourEarTips.supplied]
  let conditional := [``FourColor.CoreTenTriangleContinuation.cap_colour,
    ``FourColor.CoreTenTriangleContinuation.colourable,
    ``FourColor.NativeSmallEarTriangleContinuation.colourable,
    ``FourColor.OriginalSmallEarTriangleContinuation.colourable,
    ``FourColor.CoreTenWheelChordContinuation.colourable,
    ``FourColor.CoreTenWheelChordContinuation.colourable_or_chordless,
    ``FourColor.NativeSmallEarChordlessFrontier.supplied,
    ``FourColor.OriginalChordlessEarFrontier.supplied]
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
    unless env.contains root do throwError m!"Missing core triangle theorem: {root}"
    let mut todo := [root]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let name := todo.head!
      todo := todo.tail!
      if !seen.contains name then
        seen := seen.insert name
        all := all.insert name
        if forbidden.any (·.isPrefixOf name) then
          throwError m!"Forbidden core triangle dependency in {root}: {name}"
        if geometric.contains root && recursion.any (·.isPrefixOf name) then
          throwError m!"Colouring induction hidden in triangle geometry: {root}"
        if let some declaration := env.find? name then
          todo := declaration.getUsedConstantsAsSet.toList ++ todo
    if root == ``FourColor.OriginalChordlessEarFrontier.supplied then
      for required in [``FourColor.OriginalWheelSimpleEntry.supplied,
          ``FourColor.NativeSmallEarChordlessFrontier.supplied,
          ``FourColor.NativeTightEarBatch.supplied,
          ``FourColor.NativeEarPairCyclicReading.paired_indices,
          ``FourColor.CoreTenWheelChordContinuation.colourable_or_chordless,
          ``FourColor.WheelChordTriangleSplit.supplied,
          ``FourColor.FlankedTriangleSplit.supplied,
          ``FourColor.CoreTenTriangleCapAdmission.supplied,
          ``FourColor.CoreTriangleCapAdmission.strict_darts,
          ``FourColor.IntrinsicSphericalAssembly.reconstruct,
          ``FourColor.NativeEarBatch.Form.reconstruct,
          ``FourColor.OriginalWheelNativeDomain.reconstruct] do
        unless seen.contains required do
          throwError m!"Missing actual core split or complete reconstruction: {required}"
    if root == ``FourColor.NativeSmallEarTriangleContinuation.colourable ||
        root == ``FourColor.NativeSmallEarChordlessFrontier.supplied then
      if seen.contains ``FourColor.NativeSourceReturnFrontier.SourceSmaller then
        throwError m!"Native core triangle unexpectedly uses source induction: {root}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected core triangle axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Low-core triangle continuation: {roots.length} roots, \
    {all.toList.length} declarations. Standard axioms only. Actual nonconsecutive \
    rim chords supply proper cuts; both caps are admitted below core degree \
    eleven and reconstruct the complete parent and original source. Geometry \
    is independent of colouring induction. Chordless small-ear continuation, \
    full native/source induction and independent small sources remain open. \
    No completed Four Colour theorem, original certificates or discharging."
