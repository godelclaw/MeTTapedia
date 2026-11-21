import MettapediaFourColor.FourEarTerminalContinuation
import MettapediaFourColor.FiveEarFlexibleContinuation
import Lean.Util.CollectAxioms

/-! Audit of paired terminal repair and the two actual joint ear continuations. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let geometric := [``FourColor.PairedTerminalWheel.Data.strict_darts,
    ``FourColor.PairedTerminalWheelCarrierRepair.planar_and_faithful,
    ``FourColor.PairedTerminalWheelCarrierRepair.smaller_admissible,
    ``FourColor.PairedTerminalWheelControl.occurrence,
    ``FourColor.PairedTerminalWheelControl.actual_smaller_carrier,
    ``FourColor.PairedTerminalWheelAdmitted.sphere,
    ``FourColor.PairedTerminalWheelAdmitted.minimum,
    ``FourColor.PairedTerminalWheelAdmitted.upper,
    ``FourColor.PairedTerminalWheelAdmitted.remote,
    ``FourColor.PairedTerminalWheelAdmitted.odd_exact,
    ``FourColor.PairedTerminalWheelAdmitted.low,
    ``FourColor.PairedTerminalWheelAdmitted.edges_exact,
    ``FourColor.PairedTerminalWheelAdmitted.strict_darts,
    ``FourColor.FourEarTerminalContinuation.sphere,
    ``FourColor.FourEarTerminalContinuation.odd_exact,
    ``FourColor.FourEarTerminalContinuation.operation,
    ``FourColor.FiveEarFlexibleContinuation.sphere,
    ``FourColor.FiveEarFlexibleContinuation.odd_exact,
    ``FourColor.FiveEarFlexibleContinuation.operation]
  let repairs := [``FourColor.PairedPathRepair.repair,
    ``FourColor.PairedPathRepair.cycle,
    ``FourColor.PairedTerminalWheel.repair_core,
    ``FourColor.PairedTerminalWheel.reconstruct,
    ``FourColor.PairedTerminalWheelCarrierRepair.reconstruct,
    ``FourColor.PairedTerminalWheelAdmitted.reconstruct,
    ``FourColor.FourEarTerminalContinuation.reconstruct,
    ``FourColor.FiveEarFlexibleContinuation.reconstruct]
  let conditional := [``FourColor.PairedTerminalWheelAdmitted.supplied,
    ``FourColor.FourEarTerminalContinuation.supplied,
    ``FourColor.FiveEarFlexibleContinuation.supplied]
  let forbidden := [`sorryAx, `Lean.ofReduceBool,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.TriangleChainComplete,
    `FourColor.Bulk, `FourColor.Present, `FourColor.Reduce,
    `FourColor.theConfig, `FourColor.theRedpart, `FourColor.Discharge,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `FourColor.P2Replay62, `FourColor.Hypermap.MinimalCounterExample,
    `FourColor.GraphBackedVertexMinimalTaitCounterexample,
    `FourColor.checkCert_sound, `FourColor.check_reducible_valid,
    `FourColor.reducibility, `FourColor.reducible_all]
  let recursive := [`FourColor.NativeSourceReturnFrontier.SourceSmaller,
    `FourColor.NativeTwoSeamContinuation.Smaller]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut all : NameSet := {}
  for root in geometric ++ repairs ++ conditional do
    unless env.contains root do throwError m!"Missing theorem: {root}"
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
        if !conditional.contains root && recursive.any (·.isPrefixOf name) then
          throwError m!"Recursive colouring premise in closed operation {root}: {name}"
        if let some info := env.find? name then
          todo := info.getUsedConstantsAsSet.toList ++ todo
    if root == ``FourColor.FourEarTerminalContinuation.operation then
      for required in [``FourColor.NativeEarBatch.supplied,
          ``FourColor.PairedPathRepair.repair,
          ``FourColor.PairedTerminalWheel.reconstruct] do
        unless seen.contains required do throwError m!"Missing joint obligation: {required}"
    if root == ``FourColor.FiveEarFlexibleContinuation.operation then
      for required in [``FourColor.NativeEarBatch.supplied,
          ``FourColor.FlexibleWheel.reconstruct] do
        unless seen.contains required do throwError m!"Missing joint obligation: {required}"
    if conditional.contains root then
      unless seen.contains ``FourColor.NativeTwoSeamContinuation.Smaller do
        throwError "Conditional consumer lost its explicit strict induction premise"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Paired ear continuations: {geometric.length} operation roots, \
    {repairs.length} repair roots, {conditional.length} explicitly conditional \
    induction consumers; {all.toList.length} declarations. Standard axioms only. \
    Actual four-ear and five-ear parents reduce from 41 to 21 and 45 to 22 \
    vertices. Their children have ten and nine odd off-core vertices. The \
    complete native/source induction, universal supply and original bases remain open."
