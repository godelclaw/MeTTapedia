import MettapediaFourColor.NativeSimpleSaturatedFrontier
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.ParallelCapOddBudget.count,
    ``FourColor.ParallelCapOddBudget.positive,
    ``FourColor.ParallelCapOddBudget.paired,
    ``FourColor.NativeParallelJointOdd.joint_interior,
    ``FourColor.NativeParallelJointOdd.paired_budgets,
    ``FourColor.NativeParallelJointOdd.normalized_away,
    ``FourColor.NativeParallelJointOdd.frame,
    ``FourColor.NativeParallelJointOdd.admitted,
    ``FourColor.NativeParallelCoreContinuation.raw_colour,
    ``FourColor.NativeParallelCoreContinuation.supplied,
    ``FourColor.NativeParallelCoreContinuation.simple_or_colourable,
    ``FourColor.NativeSimpleSaturatedFrontier.supplied,
    ``FourColor.NativeSimpleSaturatedFrontier.core_link_distinct]
  let forbidden := [`sorryAx, `Lean.ofReduceBool,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.TriangleChainComplete,
    `FourColor.Bulk, `FourColor.Present, `FourColor.Configurations,
    `FourColor.theConfig, `FourColor.theRedpart, `FourColor.Discharge,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `FourColor.P2Replay62, `FourColor.Hypermap.MinimalCounterExample,
    `FourColor.ReferenceEvenWheelExclusion, `FourColor.ReferenceSixStarSupply]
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
    if root == ``FourColor.NativeParallelJointOdd.admitted then
      for required in [``FourColor.NativeParallelJointOdd.paired_budgets,
        ``FourColor.NativeParallelJointOdd.normalized_away,
        ``FourColor.NativeSimpleNormalization.normalize,
        ``FourColor.NativeParallelCapGeometry.strict_darts] do
        unless seen.contains required do
          throwError m!"Missing independently admitted actual cap: {required}"
    if root == ``FourColor.NativeSimpleSaturatedFrontier.supplied then
      for required in [``FourColor.NativeParallelJointOdd.paired_budgets,
        ``FourColor.NativeOddPairExclusion.odd_outside_clique,
        ``FourColor.CliqueSeparatorColouring.reconstruct,
        ``FourColor.NativeParallelCoreContinuation.simple_or_colourable] do
        unless seen.contains required do
          throwError m!"Missing joint cap reconstruction or supply: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Parallel core continuation: {roots.length} roots; {all.toList.length} declarations. \
    Standard axioms only. Complementary caps retain the source odd budget, \
    independently admitted strict outputs and off-core simplicity. Complete \
    cap colourings reconstruct jointly. The unresolved frontier is simple. \
    Universal cell/contact supply, strict induction discharge and original \
    small bases remain open."
