import MettapediaFourColor.GeometricWheelSourceColouring
import Lean.Util.CollectAxioms

/-! Dependency audit for geometric wheel leaflessness and actual source colouring. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let geometric := [``FourColor.MatchedWheelClusterLeaves.no_leaf,
    ``FourColor.MatchedWheelClusterLeaves.geometric_hats,
    ``FourColor.MatchedWheelClusterLeaves.geometric,
    ``FourColor.MatchedWheelSaturatedSourceColouring.core_large]
  let consumers := [``FourColor.MatchedWheelSaturatedSourceColouring.colourable,
    ``FourColor.GeometricWheelSourceColouring.colourable]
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
  let geometryForbidden := [`FourColor.SourceLowOddHingeFrontier,
    `FourColor.SourceRegionDensity.colourable_or_bound,
    `FourColor.NativeFivePortSourceColouring.colourable_of_cut,
    `FourColor.NativeSevenOdd.colourable,
    `FourColor.EulerianSimpleColouring.three_colourable,
    `FourColor.EulerianSimpleColouring.four_colourable]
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
    if root == ``FourColor.GeometricWheelSourceColouring.colourable then
      for required in [``FourColor.MatchedWheelClusterLeaves.geometric_hats,
          ``FourColor.MatchedWheelClusterLeaves.no_leaf,
          ``FourColor.MatchedWheelSaturatedSourceColouring.core_large,
          ``FourColor.MatchedWheelSourceContinuation.supplied,
          ``FourColor.SourceLowOddHingeFrontier.colourable_of_no_core_leaf] do
        unless seen.contains required do
          throwError m!"Missing geometric source obligation: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Geometric wheel source: {geometric.length} geometric roots and \
    {consumers.length} source consumers; {all.toList.length} declarations. \
    Standard axioms only. Recognition supplies two actual petal contacts \
    at each hat and rules out leaves in the contracted original cluster. \
    An immediate normalized wheel in the saturated residual domain colours \
    its actual original five/six sphere, without recursive colouring inputs, \
    original configuration certificates or discharging. Later fold histories, \
    universal residual supply and independent small sources remain open."
