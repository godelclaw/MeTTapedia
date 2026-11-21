import MettapediaFourColor.NativeBalancedParallel
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.NativeBoundedNormalization.normalize,
    ``FourColor.NativeSixOdd.parallel_supplied,
    ``FourColor.NativeSixOdd.triangle_supplied,
    ``FourColor.NativeSixOdd.four_supplied,
    ``FourColor.NativeSixOdd.paid_supplied,
    ``FourColor.NativeSixOdd.isolated_supplied,
    ``FourColor.NativeSixOdd.low_supplied,
    ``FourColor.NativeSixOdd.colourable_of_low,
    ``FourColor.NativeSixOdd.colourable,
    ``FourColor.NativeBalancedParallel.cap_odd_bound,
    ``FourColor.NativeBalancedParallel.supplied]
  let forbidden := [`sorryAx, `Lean.ofReduceBool,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.TriangleChainComplete,
    `FourColor.Bulk, `FourColor.Present, `FourColor.Configurations,
    `FourColor.theConfig, `FourColor.theRedpart, `FourColor.Discharge,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `FourColor.P2Replay62, `FourColor.Hypermap.MinimalCounterExample,
    `FourColor.ReferenceEvenWheelExclusion, `FourColor.ReferenceSixStarSupply,
    `FourColor.NativeTwoSeamContinuation.Smaller,
    `FourColor.NativeSourceReturnFrontier.SourceSmaller]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let closed := [``FourColor.NativeSixOdd.colourable_of_low,
    ``FourColor.NativeSixOdd.colourable, ``FourColor.NativeBalancedParallel.supplied]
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
    if closed.contains root then
      let some info := env.find? root | throwError m!"Missing root: {root}"
      if info.type.getUsedConstantsAsSet.contains ``FourColor.NativeSixOdd.Smaller then
        throwError m!"Undischarged recursive interface in statement of {root}"
      for required in [``FourColor.NativeBoundedNormalization.normalize,
        ``FourColor.NativeSixOdd.step, ``FourColor.NativeJointEarSupply.supplied_pair,
        ``FourColor.NativeTriangleAdaptiveBudget.interior_positive,
        ``FourColor.ParallelCapOddBudget.paired] do
        unless seen.contains required do
          throwError m!"Missing geometric induction branch: {required}"
    if root == ``FourColor.NativeBalancedParallel.supplied then
      for required in [``FourColor.NativeSixOdd.colourable,
        ``FourColor.NativeBalancedParallel.cap_odd_bound,
        ``FourColor.CliqueSeparatorColouring.reconstruct] do
        unless seen.contains required do
          throwError m!"Missing independently closed shared-cap consumer: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Six-odd native closure: {roots.length} roots; {all.toList.length} declarations. \
    Standard axioms only. The native and source recursive hypotheses, completed \
    Four Colour theorem, original certificates, discharging and bulk colouring \
    tables are excluded. Geometry supplies a low operation; strict actual-dart \
    induction closes all six-odd children. Balanced source shores reconstruct \
    jointly. Saturated twelve-odd supply and original small bases remain open."

#check FourColor.NativeSixOdd.colourable
#check FourColor.NativeBalancedParallel.supplied
