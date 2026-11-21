import MettapediaFourColor.NativeSimpleSaturatedFrontier
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.NativeSixOdd.colourable,
    ``FourColor.NativeSevenOdd.single,
    ``FourColor.NativeSevenOdd.colourable,
    ``FourColor.NativeParallelCapResource.joint_upper,
    ``FourColor.NativeParallelCapResource.one_seven,
    ``FourColor.NativeParallelCapResource.one_colourable,
    ``FourColor.NativeSubmapReductionLift.lift,
    ``FourColor.NativeSubmapReductionLift.positive,
    ``FourColor.NativeOneSidedParallel.reconstruct,
    ``FourColor.NativeOneSidedParallel.to_source,
    ``FourColor.NativeOneSidedParallel.supplied,
    ``FourColor.NativeOneSidedParallel.simple_or_colourable,
    ``FourColor.NativeSimpleSaturatedFrontier.supplied]
  let forbidden := [`sorryAx, `Lean.ofReduceBool,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.TriangleChainComplete,
    `FourColor.Bulk, `FourColor.Present, `FourColor.Configurations,
    `FourColor.theConfig, `FourColor.theRedpart, `FourColor.Discharge,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `FourColor.P2Replay62, `FourColor.Hypermap.MinimalCounterExample,
    `FourColor.ReferenceEvenWheelExclusion, `FourColor.ReferenceSixStarSupply]
  let recursive := [``FourColor.NativeTwoSeamContinuation.Smaller,
    ``FourColor.NativeSourceReturnFrontier.SourceSmaller,
    ``FourColor.NativeSixOdd.Smaller, ``FourColor.NativeSevenOdd.Smaller]
  let supplied := [``FourColor.NativeSixOdd.colourable,
    ``FourColor.NativeSevenOdd.colourable,
    ``FourColor.NativeParallelCapResource.one_colourable,
    ``FourColor.NativeOneSidedParallel.supplied]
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
    if supplied.contains root then
      let some info := env.find? root | throwError m!"Missing theorem: {root}"
      for name in recursive do
        if info.type.getUsedConstantsAsSet.contains name then
          throwError m!"Recursive input remains in {root}: {name}"
      for name in recursive.take 2 do
        if seen.contains name then
          throwError m!"Old recursive interface used by supplied construction: {name}"
    if root == ``FourColor.NativeSevenOdd.colourable then
      for required in [``FourColor.NativeSevenOdd.single,
        ``FourColor.NativeMarkerBudget.change,
        ``FourColor.NativePaidThreeReduction.paid_budget,
        ``FourColor.NativeBoundedNormalization.normalize,
        ``FourColor.NativeJointEarSupply.supplied_pair] do
        unless seen.contains required do
          throwError m!"Missing actual seven-odd induction branch: {required}"
    if root == ``FourColor.NativeOneSidedParallel.supplied then
      for required in [``FourColor.NativeParallelCapResource.one_seven,
        ``FourColor.NativeSevenOdd.colourable, ``FourColor.NativeOneSidedParallel.reconstruct,
        ``FourColor.NativeSubmapReductionLift.lift, ``FourColor.NativeSubmapReductionLift.positive,
        ``FourColor.NativeParallelJointOdd.normalized_away,
        ``FourColor.NativeSourceNormalization.normalize,
        ``FourColor.NativeParallelCapQuotient.graph,
        ``FourColor.NativeSubmapReductionLift.source_lift,
        ``FourColor.NativeParallelConnectedFibres.core_connected,
        ``FourColor.NativePuncturedConnectivity.supplied] do
        unless seen.contains required do
          throwError m!"Missing actual one-sided reduction obligation: {required}"
    if root == ``FourColor.NativeSimpleSaturatedFrontier.supplied then
      unless seen.contains ``FourColor.NativeOneSidedParallel.supplied do
        throwError "Saturated frontier does not consume the one-sided reduction"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Seven-odd native closure: {roots.length} roots; {all.toList.length} declarations. \
    Standard axioms only. Both six- and seven-odd final theorems discharge \
    recursion. Every actual parallel cut independently colours a cap and \
    supplies at most one strict native child with retained dart identities, \
    compatible complete witnesses and off-core simplicity. The saturated \
    twelve-odd frontier still assumes native and source induction. Original \
    small bases and universal higher-degree coverage remain open."

#check FourColor.NativeSevenOdd.colourable
#check FourColor.NativeOneSidedParallel.supplied
