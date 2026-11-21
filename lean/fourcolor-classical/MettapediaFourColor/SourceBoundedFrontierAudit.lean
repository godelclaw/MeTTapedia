import MettapediaFourColor.SourceRetainedWheelFrontierColouring
import Lean.Util.CollectAxioms

/-! Audit of shared frontier peeling and complete large-source-region consumers. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.SourceSmallDeficitConnected.connected,
    ``FourColor.SourceBoundedFrontierColouring.colourable,
    ``FourColor.SourceRetainedWheelFrontierColouring.four_with_large_interior,
    ``FourColor.SourceRetainedWheelFrontierColouring.four_pentagon_small_or_colour,
    ``FourColor.SourceRetainedWheelFrontierColouring.colourable_of_ten_large,
    ``FourColor.SourceRetainedWheelFrontierColouring.five_with_extra_edges]
  let consumers := roots.drop 2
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
          ``FourColor.SourceBoundedFrontierColouring.colourable,
          ``FourColor.SourceSmallDeficitConnected.connected,
          ``FourColor.SourceTightFivePentagonRegion.colourable_or_bound,
          ``FourColor.SourceRegionFrontier.exterior_connected,
          ``FourColor.SourceRegionSevenBoundary.interior_closed,
          ``FourColor.NativeFivePortSourceColouring.colourable_of_cut] do
        unless seen.contains required do
          throwError m!"Missing source supply, peeling or reconstruction: {required}"
    if root == ``FourColor.SourceRetainedWheelFrontierColouring.four_with_large_interior ||
        root == ``FourColor.SourceRetainedWheelFrontierColouring.four_pentagon_small_or_colour then
      unless seen.contains ``FourColor.SourceFlatStarBridgeColouring.colourable do
        throwError "The four-pentagon consumer must include the closed bridge alternative"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Bounded source frontier: {roots.length} roots, \
    {all.toList.length} declarations, standard axioms only. One actual \
    peeling argument handles the eight-edge frontier with four pentagons \
    and the seven-edge frontier with five. Large retained-wheel source \
    regions reconstruct complete original colourings without recursive \
    colouring premises, the complete theorem, original certificates, \
    discharging or minimality. The small four-pentagon region, remaining \
    five-pentagon alternatives, universal induction and independent \
    original bases remain open."

#check FourColor.SourceBoundedFrontierColouring.colourable
#check FourColor.SourceRetainedWheelFrontierColouring.four_with_large_interior
#check FourColor.SourceRetainedWheelFrontierColouring.five_with_extra_edges
