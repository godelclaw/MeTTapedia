import MettapediaFourColor.SourceRetainedWheelThreePentagons
import Lean.Util.CollectAxioms

/-! Audit of the seven-edge frontier and its complete source-colouring consumer. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.SourceRegionComponentSlack.rest_exterior_connected,
    ``FourColor.SourceRegionComponentSlack.positive_deficit,
    ``FourColor.SourceRegionComponentSlack.colourable_or_connected,
    ``FourColor.SourceRegionSevenBoundary.colourable_or_count,
    ``FourColor.SourceRegionSevenBoundary.covered_of_count,
    ``FourColor.SourceRegionSevenBoundary.interior_closed,
    ``FourColor.SourceRegionSevenBoundary.boundary_bounds,
    ``FourColor.SourceRegionMarkedSix.vertex_count,
    ``FourColor.SourceRegionMarkedSix.edge_count,
    ``FourColor.SourceRegionMarkedSix.exterior_connected,
    ``FourColor.SourceRegionMarkedSix.degree_pentagon_budget,
    ``FourColor.SourceBoundaryInteriorBudget.budget,
    ``FourColor.SourceThreePentagonFlatStar.colourable,
    ``FourColor.SourceRetainedWheelInteriorFrame.supplied,
    ``FourColor.SourceRetainedWheelThreePentagons.five_ears,
    ``FourColor.SourceRetainedWheelThreePentagons.remaining_cases]
  let consumers := [``FourColor.SourceRetainedWheelThreePentagons.five_ears,
    ``FourColor.SourceRetainedWheelThreePentagons.remaining_cases]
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
    `FourColor.NativeTwoSeamContinuation.Smaller,
    `FourColor.NativeSourceReturnFrontier.SourceSmaller,
    `FourColor.NativeSixOdd.Smaller, `FourColor.NativeSevenOdd.Smaller,
    `FourColor.NativeEightOdd.Smaller]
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
        if let some declaration := env.find? name then
          todo := declaration.getUsedConstantsAsSet.toList ++ todo
    if consumers.contains root then
      for required in [``FourColor.SourceRetainedWheelInteriorFrame.supplied,
          ``FourColor.CoreWheelFootprint.footprint_card,
          ``FourColor.SourceEarHingeBudget.interior_lower,
          ``FourColor.SourceRegionComponentSlack.colourable_or_connected,
          ``FourColor.SourceThreePentagonFlatStar.colourable,
          ``FourColor.SourceRegionSevenBoundary.colourable_or_count,
          ``FourColor.SourceRegionMarkedSix.degree_pentagon_budget,
          ``FourColor.NativeFivePortSourceColouring.colourable_of_cut] do
        unless seen.contains required do
          throwError m!"Missing supplied geometry or complete reconstruction: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Three-pentagon source: {roots.length} roots, \
    {all.toList.length} declarations, standard axioms only. Actual retained-wheel \
    geometry supplies a complete source colouring with five ears and at most \
    three absorbed pentagons. No recursive colouring premise, complete theorem, \
    original certificates, discharging or minimality. Five ears with four or \
    five absorbed pentagons, universal induction and independent bases remain open."

#check FourColor.SourceRetainedWheelThreePentagons.five_ears
#check FourColor.SourceRetainedWheelThreePentagons.remaining_cases
