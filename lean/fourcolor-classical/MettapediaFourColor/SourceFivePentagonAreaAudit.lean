import MettapediaFourColor.SourceRetainedWheelFrontierColouring
import Lean.Util.CollectAxioms

/-! Audit of iterated geometric peeling and complete five-pentagon source consumers. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.SourceRegionStrictDensity.bound_eight,
    ``FourColor.SourceCurvatureRegionConnected.singleton,
    ``FourColor.SourceCurvatureRegionConnected.colourable_or_connected,
    ``FourColor.SourceFrontierPeeling.supplied,
    ``FourColor.SourceTenPentagonColouring.colourable,
    ``FourColor.SourceBridgeRegionColouring.colourable,
    ``FourColor.SourceElevenPentagonColouring.colourable,
    ``FourColor.SourceRegionNineBoundary.colourable_or_frontier,
    ``FourColor.SourceTwelvePentagonColouring.colourable,
    ``FourColor.SourceRetainedWheelFrontierColouring.five_with_large_interior,
    ``FourColor.SourceRetainedWheelFrontierColouring.colourable_of_large_interior,
    ``FourColor.SourceRetainedWheelFrontierColouring.small_or_colour]
  let consumers := roots.drop 9
  let pureGeometry := [``FourColor.SourceRegionStrictDensity.bound_eight,
    ``FourColor.SourceCurvatureRegionConnected.singleton,
    ``FourColor.SourceFrontierPeeling.supplied]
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
        if pureGeometry.contains root &&
            (`FourColor.NativeFivePortSourceColouring).isPrefixOf name then
          throwError m!"Geometric supply depends on a colouring consumer: {name}"
        if let some declaration := env.find? name then
          todo := declaration.getUsedConstantsAsSet.toList ++ todo
    if consumers.contains root then
      for required in [``FourColor.SourceRetainedWheelInteriorFrame.supplied,
          ``FourColor.SourceTwelvePentagonColouring.colourable,
          ``FourColor.SourceElevenPentagonColouring.colourable,
          ``FourColor.SourceTenPentagonColouring.colourable,
          ``FourColor.SourceFrontierPeeling.supplied,
          ``FourColor.SourceRegionNineBoundary.colourable_or_frontier,
          ``FourColor.SourceCurvatureRegionConnected.colourable_or_connected,
          ``FourColor.SourceBridgeRegionColouring.colourable,
          ``FourColor.SourceBridgePartition.exteriors,
          ``FourColor.NativeFivePortSourceColouring.colourable_of_cut] do
        unless seen.contains required do
          throwError m!"Missing actual peeling, bridge geometry or reconstruction: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Five-pentagon source area: {roots.length} roots, \
    {all.toList.length} declarations, standard axioms only. Actual connected \
    exteriors and complete frontier coverage supply repeated peeling. \
    Deficits ten, eleven and twelve close at twenty, twenty-eight and \
    thirty-seven selected vertices. The actual retained-wheel consumer \
    reconstructs the complete original colouring. No complete theorem, \
    original certificates, discharging, minimality or recursive colouring \
    premises. The residual is a selected region of at most thirty-six \
    vertices inside an arbitrary exterior; its repair, universal induction \
    and independent original bases remain open."

#check FourColor.SourceTwelvePentagonColouring.colourable
#check FourColor.SourceRetainedWheelFrontierColouring.colourable_of_large_interior
#check FourColor.SourceRetainedWheelFrontierColouring.small_or_colour
