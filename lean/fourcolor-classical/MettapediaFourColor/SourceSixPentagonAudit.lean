import MettapediaFourColor.SourceSixEarWheelSupply
import Lean.Util.CollectAxioms

/-! Audit of original-pentagon retention and actual six-ear source consumers. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let geometric := [``FourColor.SourcePentagonCore.grows,
    ``FourColor.SourcePentagonCore.count_le,
    ``FourColor.SourceSixEarWheelPentagons.after_ears,
    ``FourColor.SourceSixEarWheelPentagons.large_after_ears,
    ``FourColor.SourceSixEarWheelPentagons.after_wheel,
    ``FourColor.SourceSixEarWheelPentagons.large_after_wheel,
    ``FourColor.SourceSixEarWheelSupply.supplied]
  let consumers := [``FourColor.SourcePentagonCoreColouring.colourable_or_five,
    ``FourColor.SourcePentagonCoreColouring.colourable_of_six,
    ``FourColor.SourcePentagonCoreColouring.colourable_of_retained_six,
    ``FourColor.SourceSixEarWheelPentagons.colourable,
    ``FourColor.SourceSixEarWheelPentagons.colourable_after]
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
  let geometryForbidden := [`FourColor.SourceLowOddSaturatedFrontier,
    `FourColor.SourcePentagonCoreColouring,
    `FourColor.SourceRegionDensity.colourable_or_bound,
    `FourColor.NativeFivePortSourceColouring.colourable_of_cut,
    `FourColor.NativeSevenOdd.colourable]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut all : NameSet := {}
  for root in geometric ++ consumers do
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
        if geometric.contains root && geometryForbidden.any (·.isPrefixOf name) then
          throwError m!"Colouring input in geometric supplier {root}: {name}"
        if let some info := env.find? name then
          todo := info.getUsedConstantsAsSet.toList ++ todo
    if root == ``FourColor.SourceSixEarWheelSupply.supplied then
      for required in [``FourColor.NativeTightTwelveOccurrence.supplied,
          ``FourColor.NativeTightEarInterface.supplied,
          ``FourColor.SourceSixEarWheelPentagons.after_ears,
          ``FourColor.SourceSixEarWheelPentagons.large_after_ears] do
        unless seen.contains required do
          throwError m!"Missing actual six-ear supply obligation: {required}"
    if root == ``FourColor.SourceSixEarWheelPentagons.colourable then
      for required in [``FourColor.SourceEarWheelContinuation.supplied,
          ``FourColor.SourcePentagonCoreColouring.colourable_of_six,
          ``FourColor.SourceSixEarWheelPentagons.after_wheel] do
        unless seen.contains required do
          throwError m!"Missing actual immediate source consumer: {required}"
    if root == ``FourColor.SourceSixEarWheelPentagons.colourable_after then
      for required in [``FourColor.SourcePentagonCore.grows,
          ``FourColor.SourcePentagonCoreColouring.colourable_of_retained_six,
          ``FourColor.SourceSixEarWheelPentagons.after_wheel] do
        unless seen.contains required do
          throwError m!"Missing retained-core source consumer: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Six original pentagons: {geometric.length} geometric roots and \
    {consumers.length} source consumers; {all.toList.length} declarations. \
    Standard axioms only. Actual tight six-ear geometry supplies the wheel, \
    six absorbed original pentagons and seven source vertices. These original \
    pentagons persist under every core-preserving quotient. An immediate or \
    later source-admitted simple saturated residual therefore colours the \
    original five/six source independently of recursive colouring hypotheses. \
    Universal continuation admission, sparse low-pentagon cores and original \
    small source bases remain open."
