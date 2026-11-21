import MettapediaFourColor.SourceRetainedWheelFrontierColouring
import Lean.Util.CollectAxioms

/-! Audit of actual source bridge splitting and complete source-colouring closure. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.BridgeVertexSplit.classify,
    ``FourColor.BridgeVertexSplit.unique_crossing,
    ``FourColor.BridgeVertexSplit.left_connected,
    ``FourColor.BridgeVertexSplit.right_connected,
    ``FourColor.BridgeVertexSplit.edge_count,
    ``FourColor.SourceBridgePartition.vertex_count,
    ``FourColor.SourceBridgePartition.edge_count,
    ``FourColor.SourceBridgePartition.exterior_contact,
    ``FourColor.SourceBridgePartition.exteriors,
    ``FourColor.SourceBridgePartition.star_shores,
    ``FourColor.SourceFlatStarBridgeColouring.colourable,
    ``FourColor.SourceRetainedWheelFrontierColouring.four_pentagon_frontier]
  let consumers := [``FourColor.SourceFlatStarBridgeColouring.colourable,
    ``FourColor.SourceRetainedWheelFrontierColouring.four_pentagon_frontier]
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
      for required in [``FourColor.SourceBridgePartition.exteriors,
          ``FourColor.SourceBridgePartition.star_shores,
          ``FourColor.SourceBridgePartition.edge_count,
          ``FourColor.BridgeVertexSplit.edge_count,
          ``FourColor.SourceFlatStarRegion.at_nine,
          ``FourColor.NativeFivePortSourceColouring.colourable_of_cut] do
        unless seen.contains required do
          throwError m!"Missing actual bridge geometry or complete reconstruction: {required}"
    if root == ``FourColor.SourceRetainedWheelFrontierColouring.four_pentagon_frontier then
      for required in [``FourColor.SourceRetainedWheelInteriorFrame.supplied,
          ``FourColor.SourceFlatStarBridgeColouring.colourable,
          ``FourColor.SourceRegionEightBoundary.covered_or_bridge] do
        unless seen.contains required do
          throwError m!"Missing actual source bridge closure: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Source bridge closure: {roots.length} roots, \
    {all.toList.length} declarations, standard axioms only. Actual bridge \
    shores preserve connected exteriors and the complete all-six star. \
    Exact edge accounting forces the opposite shore to be a singleton and \
    reconstructs a complete original-source colouring. The four-pentagon \
    residual now supplies only the eight-edge frontier. No recursive \
    colouring premise, complete theorem, original certificates, discharging \
    or minimality. Eight-frontier repair, five-pentagon cases, universal \
    induction and independent original bases remain open."

#check FourColor.SourceFlatStarBridgeColouring.colourable
#check FourColor.SourceRetainedWheelFrontierColouring.four_pentagon_frontier
