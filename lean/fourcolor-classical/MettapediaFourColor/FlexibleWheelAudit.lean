import MettapediaFourColor.FlexibleWheelAdmitted
import Lean.Util.CollectAxioms

/-! Dependency audit for flexible-spoke reconstruction and its actual strict consumer. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let geometric := [``FourColor.FlexibleWheel.Data.strict_darts,
    ``FourColor.FlexibleWheelCarrierRepair.planar_and_faithful,
    ``FourColor.FlexibleWheelCarrierRepair.smaller_admissible,
    ``FourColor.FlexibleWheelControl.occurrence,
    ``FourColor.FlexibleWheelControl.actual_smaller_carrier,
    ``FourColor.FlexibleWheelAdmitted.sphere,
    ``FourColor.FlexibleWheelAdmitted.minimum,
    ``FourColor.FlexibleWheelAdmitted.upper,
    ``FourColor.FlexibleWheelAdmitted.remote,
    ``FourColor.FlexibleWheelAdmitted.odd_exact,
    ``FourColor.FlexibleWheelAdmitted.low,
    ``FourColor.FlexibleWheelAdmitted.edges_exact,
    ``FourColor.FlexibleWheelAdmitted.dart_projection_injective,
    ``FourColor.FlexibleWheelAdmitted.dart_projection_edge,
    ``FourColor.FlexibleWheelAdmitted.strict_darts]
  let repairs := [``FourColor.FlexibleWheel.repair_core,
    ``FourColor.FlexibleWheel.reconstruct,
    ``FourColor.FlexibleWheelCarrierRepair.reconstruct,
    ``FourColor.FlexibleWheelControl.reconstruct,
    ``FourColor.FlexibleWheelAdmitted.reconstruct,
    ``FourColor.FlexibleWheelAdmitted.operation]
  let conditional := [``FourColor.FlexibleWheelAdmitted.supplied]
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
        if geometric.contains root && name == ``FourColor.FlexibleWheel.reconstruct then
          throwError m!"Colour reconstruction used to supply geometry: {root}"
        if let some info := env.find? name then
          todo := info.getUsedConstantsAsSet.toList ++ todo
    if root == ``FourColor.FlexibleWheelAdmitted.reconstruct then
      unless seen.contains ``FourColor.FlexibleWheel.reconstruct do
        throwError "Actual consumer does not use the uniform reconstruction law"
    if conditional.contains root then
      unless seen.contains ``FourColor.NativeTwoSeamContinuation.Smaller do
        throwError "Conditional consumer lost its explicit strict induction premise"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Flexible wheel: {geometric.length} geometric roots, \
    {repairs.length} uniform repairs and consumers, {conditional.length} explicitly \
    conditional induction consumer; {all.toList.length} declarations. Standard \
    axioms only. An actual forty-vertex sphere reduces to twenty-two vertices \
    and from 228 to 120 darts. The child has nine odd off-core vertices. Universal \
    occurrence supply, recursive closure and the original source bases remain open."
