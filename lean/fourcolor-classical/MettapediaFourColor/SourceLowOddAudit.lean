import MettapediaFourColor.SourceLowOddCapConsumer
import MettapediaFourColor.SourceSevenBoundaryFan
import Lean.Util.CollectAxioms

/-! Audit of original-source low-odd closure and actual cyclic fan supply. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.OriginalLowOddAncestry.of_exact,
    ``FourColor.OriginalLowOddAncestry.Data.fourStep,
    ``FourColor.OriginalLowOddAncestry.Data.twoStep,
    ``FourColor.OriginalLowOddAncestry.Data.capStep,
    ``FourColor.OriginalLowOddTransport.four_readback,
    ``FourColor.OriginalLowOddTransport.two_readback,
    ``FourColor.OriginalLowOddTransport.cap,
    ``FourColor.OriginalWheelLowOddSource.readback,
    ``FourColor.SourceLowOddColouring.count,
    ``FourColor.SourceLowOddColouring.outside_card,
    ``FourColor.SourceLowOddColouring.supplied_single_ear,
    ``FourColor.SourceLowOddCapConsumer.colourable,
    ``FourColor.SourceEarAbsorption.original_single,
    ``FourColor.SourceEarAbsorption.original_fibres,
    ``FourColor.SourceEarAbsorption.original_graph,
    ``FourColor.SourceEarAbsorption.core_grows,
    ``FourColor.SourceSevenBoundaryFan.actual_star,
    ``FourColor.SourceSevenBoundaryFan.supplied]
  let forbidden := [`sorryAx, `Lean.ofReduceBool,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.TriangleChainComplete,
    `FourColor.Bulk, `FourColor.Present, `FourColor.Reduce,
    `FourColor.theConfig, `FourColor.theRedpart, `FourColor.Discharge,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `FourColor.P2Replay62, `FourColor.Hypermap.MinimalCounterExample,
    `FourColor.GraphBackedVertexMinimalTaitCounterexample,
    `FourColor.checkCert_sound, `FourColor.check_reducible_valid,
    `FourColor.reducibility, `FourColor.reducible_all,
    `FourColor.NativeSourceReturnFrontier.SourceSmaller,
    `FourColor.NativeTwoSeamContinuation.Smaller]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut all : NameSet := {}
  for root in roots do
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
        if let some info := env.find? name then
          todo := info.getUsedConstantsAsSet.toList ++ todo
    if root == ``FourColor.SourceLowOddCapConsumer.colourable then
      for required in [``FourColor.OriginalLowOddAncestry.Data.capStep,
          ``FourColor.OriginalLowOddTransport.cap,
          ``FourColor.NativeParallelConnectedFibres.from_source,
          ``FourColor.NativeParallelCapQuotient.source_graph,
          ``FourColor.SourceLowOddColouring.supplied_single_ear,
          ``FourColor.SourceRegionDensity.colourable_or_bound] do
        unless seen.contains required do
          throwError m!"Missing actual source-cap obligation: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Original low-odd source closure: {roots.length} roots; \
    {all.toList.length} declarations. Standard axioms only. The initial wheel, \
    actual folds, two-star cleanup and parallel caps retain the specified \
    original readback. The single-ear cap consumer reconstructs a complete \
    original-source colouring without recursive colouring inputs. The separate \
    fan theorem supplies four consecutive degree-five core neighbours; full \
    fan recognition and admission remain separate. Universal history supply, \
    multi-ear closure and original small bases remain open."

#check FourColor.SourceLowOddCapConsumer.colourable
#check FourColor.SourceSevenBoundaryFan.supplied
