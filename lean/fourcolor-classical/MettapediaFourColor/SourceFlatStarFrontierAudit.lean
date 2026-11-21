import MettapediaFourColor.SourceRetainedWheelFrontierColouring
import Lean.Util.CollectAxioms

/-! Audit of shared flat-star peeling and exact frontier source consumers. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.SourceMarkedSixDensity.colourable,
    ``FourColor.SourceFlatStarRegion.peel,
    ``FourColor.SourceFlatStarRegion.at_nine,
    ``FourColor.SourceFlatStarRegion.at_ten,
    ``FourColor.SourceBoundaryInteriorBudget.exact_budget,
    ``FourColor.SourceRetainedWheelInteriorFrame.supplied,
    ``FourColor.SourceThreePentagonFlatStar.colourable,
    ``FourColor.SourceRetainedWheelFrontierColouring.colourable_of_ten,
    ``FourColor.SourceRetainedWheelFrontierColouring.colourable_of_nine,
    ``FourColor.SourceRetainedWheelFrontierColouring.four_pentagons_remaining,
    ``FourColor.SourceRetainedWheelFrontierColouring.four_with_extra_edge,
    ``FourColor.SourceRetainedWheelFrontierColouring.four_with_boundary_pentagon,
    ``FourColor.SourceRetainedWheelFrontierColouring.remaining_cases,
    ``FourColor.SourceRegionBridge.of_uncovered,
    ``FourColor.SourceRegionEightBoundary.count,
    ``FourColor.SourceRegionEightBoundary.covered_or_bridge,
    ``FourColor.SourceRetainedWheelFrontierColouring.four_pentagon_geometry]
  let consumers := [``FourColor.SourceRetainedWheelFrontierColouring.colourable_of_ten,
    ``FourColor.SourceRetainedWheelFrontierColouring.colourable_of_nine,
    ``FourColor.SourceRetainedWheelFrontierColouring.four_pentagons_remaining,
    ``FourColor.SourceRetainedWheelFrontierColouring.four_with_extra_edge,
    ``FourColor.SourceRetainedWheelFrontierColouring.four_with_boundary_pentagon,
    ``FourColor.SourceRetainedWheelFrontierColouring.remaining_cases,
    ``FourColor.SourceRetainedWheelFrontierColouring.four_pentagon_geometry]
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
          ``FourColor.SourceBoundaryInteriorBudget.exact_budget,
          ``FourColor.CoreWheelFootprint.footprint_card,
          ``FourColor.SourceFlatStarRegion.peel,
          ``FourColor.SourceMarkedSixDensity.colourable,
          ``FourColor.SourceRegionMarkedSix.degree_pentagon_budget,
          ``FourColor.NativeFivePortSourceColouring.colourable_of_cut] do
        unless seen.contains required do
          throwError m!"Missing supplied geometry or complete reconstruction: {required}"
    if root == ``FourColor.SourceRetainedWheelFrontierColouring.four_pentagon_geometry then
      for required in [``FourColor.SourceRegionBridge.of_uncovered,
          ``FourColor.SourceRegionEightBoundary.covered_or_bridge] do
        unless seen.contains required do
          throwError m!"Missing actual eight-frontier or bridge supply: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Exact source frontier: {roots.length} roots, \
    {all.toList.length} declarations, standard axioms only. One marked-star \
    peeling law handles six and seven frontier edges. Actual source consumers \
    close the four-pentagon branch with a frontier surplus or a boundary pentagon. \
    No recursive colouring premise, complete theorem, original certificates, \
    discharging or minimality. The residual supplies an actual eight-edge frontier \
    or an induced-graph bridge. The tight eleven-deficit four-pentagon interior, \
    five-pentagon alternatives, universal induction and independent bases remain open."

#check FourColor.SourceRetainedWheelFrontierColouring.four_with_extra_edge
#check FourColor.SourceRetainedWheelFrontierColouring.four_with_boundary_pentagon
#check FourColor.SourceRetainedWheelFrontierColouring.remaining_cases
