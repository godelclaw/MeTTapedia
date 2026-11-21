import MettapediaFourColor.SourceFirstCapColouring
import Lean.Util.CollectAxioms

/-! Dependency audit of retained-wheel interiors, curvature and first-cap colouring. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let geometric := [``FourColor.SourceRetainedWheelInterior.free_within,
    ``FourColor.SourceRetainedWheelInterior.supplied,
    ``FourColor.SourceRetainedWheelInterior.geometric,
    ``FourColor.SourceExceptionalOddCount.count,
    ``FourColor.OriginalOddDefectBudget.exact_empty,
    ``FourColor.OriginalOddDefectBudget.source_count,
    ``FourColor.OriginalOddDefectBudget.four_le,
    ``FourColor.OriginalOddDefectBudget.two_le,
    ``FourColor.SourceFirstCapColouring.odd_except_tip,
    ``FourColor.SourceFirstCapColouring.exceptional_bound]
  let consumers := [``FourColor.SourceConnectedExteriorDensity.colourable_or_bound,
    ``FourColor.SourceBoundaryInteriorCurvature.colourable_or_bound,
    ``FourColor.SourceRetainedWheelCurvature.for_form,
    ``FourColor.SourceRetainedWheelCurvature.geometric,
    ``FourColor.SourceRetainedWheelColouring.colourable_of_at_most_one,
    ``FourColor.SourceRetainedWheelColouring.colourable_four_ears_of_at_most_three,
    ``FourColor.SourceRetainedWheelColouring.remaining_cases,
    ``FourColor.SourceRetainedWheelColouring.colourable_of_one_odd_defect,
    ``FourColor.SourceFirstCapColouring.colourable]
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
  let geometryForbidden := [`FourColor.SourceRegionDensity,
    `FourColor.SourceConnectedExteriorDensity,
    `FourColor.SourceLowOddSaturatedFrontier,
    `FourColor.SourcePentagonCoreColouring,
    `FourColor.SourceRetainedWheelCurvature,
    `FourColor.SourceRetainedWheelColouring,
    `FourColor.NativeFivePortSourceColouring,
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
    if root == ``FourColor.SourceRetainedWheelCurvature.geometric then
      for required in [``FourColor.SourceRetainedWheelInterior.geometric,
          ``FourColor.SourceBoundaryInteriorCurvature.colourable_or_bound] do
        unless seen.contains required do
          throwError m!"Missing geometric interior or nested curvature: {required}"
    if root == ``FourColor.SourceBoundaryInteriorCurvature.colourable_or_bound then
      for required in [``FourColor.SourceConnectedExteriorDensity.colourable_or_bound,
          ``FourColor.NestedRegionIncidence.count] do
        unless seen.contains required do
          throwError m!"Missing disconnected-interior obligation: {required}"
    if root == ``FourColor.SourceFirstCapColouring.colourable then
      for required in [``FourColor.NativeParallelCapQuotient.source_graph,
          ``FourColor.NativeParallelConnectedFibres.from_source,
          ``FourColor.OriginalLowOddTransport.cap,
          ``FourColor.SourceFirstCapColouring.exceptional_bound,
          ``FourColor.SourceRetainedWheelColouring.colourable_of_one_odd_defect] do
        unless seen.contains required do
          throwError m!"Missing actual first-cap source consumer: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Retained-wheel curvature: {geometric.length} geometric roots and \
    {consumers.length} source consumers; {all.toList.length} declarations. \
    Standard axioms only. Actual wheel geometry supplies seven strict \
    interior vertices. Source saturation requires at least two original \
    core pentagons, or four at four ears, unless the source is coloured. \
    A saturated first cap from exact parity colours its actual source; \
    ordinary two- and four-reductions do not increase the odd-defect count. \
    Multiple-defect continuation, universal recursive admission and small \
    original bases remain open."
