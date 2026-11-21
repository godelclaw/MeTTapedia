import MettapediaFourColor.SourceLowOddHingeFrontier
import Lean.Util.CollectAxioms

/-! Dependency audit for the actual source hinge supply and its colouring consumers. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let geometric := [``FourColor.SourceEarCoreBoundary.count,
    ``FourColor.SourceEarCoreBoundary.two_ears,
    ``FourColor.SourceEarHingeSupply.boundary_of_exterior,
    ``FourColor.SourceEarHingeSupply.exterior_upper,
    ``FourColor.SourceEarHingeSupply.rim_count,
    ``FourColor.SourceEarHingeSupply.unique_parent,
    ``FourColor.SourceEarHingeSupply.three_exterior,
    ``FourColor.SourceEarHingeGeometry.star,
    ``FourColor.SourceEarHingeGeometry.supplied,
    ``FourColor.SourceEarHingeGeometry.remaining_core_connected,
    ``FourColor.SourceEarHingeGeometry.supplied_connected]
  let consumers := [``FourColor.SourceLowOddHingeFrontier.colourable_or_hinge,
    ``FourColor.SourceLowOddHingeFrontier.colourable_of_no_core_leaf,
    ``FourColor.SourceLowOddHingeFrontier.colourable_of_core_minimum_two]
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
  let geometryForbidden := [`FourColor.SourceRegionDensity.colourable_or_bound,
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
    if root == ``FourColor.SourceEarHingeGeometry.supplied_connected then
      for required in [``FourColor.SourceEarCoreBoundary.count,
          ``FourColor.SourceEarCoreBoundary.two_ears,
          ``FourColor.SourceEarHingeSupply.rim_count,
          ``FourColor.SourceEarHingeSupply.unique_parent,
          ``FourColor.SourceEarHingeSupply.three_exterior,
          ``FourColor.SourceEarHingeGeometry.star,
          ``SimpleGraph.Connected.induce_compl_singleton_of_degree_eq_one] do
        unless seen.contains required do
          throwError m!"Missing actual source hinge obligation: {required}"
    if root == ``FourColor.SourceLowOddHingeFrontier.colourable_of_core_minimum_two then
      for required in [``FourColor.SourceLowOddSaturatedFrontier.remaining_cases,
          ``FourColor.SourceEarHingeGeometry.supplied_connected,
          ``FourColor.SourceLowOddHingeFrontier.colourable_of_no_core_leaf] do
        unless seen.contains required do
          throwError m!"Missing source colouring consumer: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Actual source hinges: {geometric.length} geometric roots and \
    {consumers.length} source consumers; {all.toList.length} declarations. \
    Standard axioms only. The actual alternating frontier supplies an \
    original six-valent vertex with two selected ears, three exterior \
    neighbours and a unique old-core neighbour. Removing it preserves \
    core connectivity. A core of minimum induced degree two is coloured. \
    No recursive colouring input, original configuration certificate, \
    completed theorem or discharging is used. A compatible decreasing \
    repair for the remaining leaf-core cases and universal induction \
    remain open."
