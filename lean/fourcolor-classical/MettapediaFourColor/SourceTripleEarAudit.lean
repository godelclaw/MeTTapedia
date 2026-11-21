import MettapediaFourColor.SourceLowOddSaturatedFrontier
import Lean.Util.CollectAxioms

/-! Audit of small original regions, closed three-ear colouring and its residual consumer. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.SourceRegionEuler.rank_lower,
    ``FourColor.SourceRegionStrictDensity.bound,
    ``FourColor.SourceFaceFrontier.mixed_mem,
    ``FourColor.SourceFaceFrontier.exits_card,
    ``FourColor.SourceRegionFrontier.boundary_near_outside,
    ``FourColor.SourceRegionFrontier.boundary_edges,
    ``FourColor.SourceRegionFrontier.exterior_connected,
    ``FourColor.SourceRegionSixBoundary.count,
    ``FourColor.SourceRegionSixBoundary.covered,
    ``FourColor.SourceRegionInterior.closed,
    ``FourColor.NestedRegionIncidence.count,
    ``FourColor.SourceSmallCurvatureRegion.bound,
    ``FourColor.SourceJointEarCount.lower,
    ``FourColor.SourceTripleEarColouring.colourable,
    ``FourColor.SourceTripleEarColouring.supplied_three_ear,
    ``FourColor.SourceLowOddSaturatedFrontier.remaining_cases]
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
    if root == ``FourColor.SourceTripleEarColouring.supplied_three_ear then
      for required in [``FourColor.NativeEarBatch.supplied,
          ``FourColor.SourceJointEarAbsorption.source_graph,
          ``FourColor.SourceJointEarAbsorption.source_fibres,
          ``FourColor.SourceJointEarAbsorption.source_single,
          ``FourColor.SourceJointEarAbsorption.core_degree,
          ``FourColor.SourceJointEarColouring.ear_budget,
          ``FourColor.SourceJointEarCount.lower,
          ``FourColor.SourceSmallCurvatureRegion.bound,
          ``FourColor.SourceRegionDensity.colourable_or_bound] do
        unless seen.contains required do
          throwError m!"Missing actual three-ear source obligation: {required}"
    if root == ``FourColor.SourceSmallCurvatureRegion.bound then
      for colourRoot in [``FourColor.SourceRegionDensity.colourable_or_bound,
          ``FourColor.NativeFivePortSourceColouring.colourable_of_cut,
          `FourColor.NativeSevenOdd.colourable] do
        if seen.contains colourRoot then
          throwError m!"Unexpected colouring premise in geometric region bound: {colourRoot}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Three-ear source closure: {roots.length} roots; \
    {all.toList.length} declarations. Standard axioms only. The tight original \
    region with at most three pentagons has at most nine vertices by geometry \
    alone. Joint absorption of three actual original ears gives at least ten, \
    so the original source is independently coloured. Only four and five ears \
    remain in this simple saturated frontier under the specified original \
    quotient and ancestry invariant. Universal admission, the other recursive \
    branches and independent original small bases remain open."

#check FourColor.SourceTripleEarColouring.supplied_three_ear
#check FourColor.SourceLowOddSaturatedFrontier.remaining_cases
