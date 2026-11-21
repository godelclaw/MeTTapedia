import MettapediaFourColor.ConeApexReadbackObstruction
import Lean.Util.CollectAxioms

/-! Dependency audit for the exact cone-to-apex readback obstruction. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.ConeApexReadbackObstruction.source_colourable,
    ``FourColor.ConeApexReadbackObstruction.obstruction,
    ``FourColor.ConeApexReadbackObstruction.proper,
    ``FourColor.ConeApexReadbackObstruction.no_readback]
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
    `FourColor.NativeTwoSeamContinuation.Smaller,
    `FourColor.SourceRegionDensity.colourable_or_bound,
    `FourColor.NativeFivePortSourceColouring.colourable_of_cut,
    `FourColor.NativeSevenOdd.colourable,
    `FourColor.EulerianSimpleColouring.three_colourable,
    `FourColor.EulerianSimpleColouring.four_colourable]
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
    if root == ``FourColor.ConeApexReadbackObstruction.no_readback then
      for required in [``FourColor.ConeApexReadbackObstruction.obstruction,
          ``FourColor.PentagonalConeColouring.graph] do
        unless seen.contains required do
          throwError m!"Missing actual conical adjacency in {root}: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Cone apex readback: {roots.length} roots; \
    {all.toList.length} declarations. Standard axioms only. The actual \
    radius-two cone and ten-port fan are colourable. One complete fan \
    field cannot extend pointwise over the cone. Two adjacent actual \
    inner vertices are each forced to zero. Compatible exterior \
    recolouring and universal admitted-frontier repair remain separate."
