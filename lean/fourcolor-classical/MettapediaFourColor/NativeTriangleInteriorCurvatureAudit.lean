import MettapediaFourColor.NativeTriangleInteriorCurvature
import Lean.Util.CollectAxioms

/-! Dependency audit for native triangular-cap interior curvature. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.NativeTriangleInteriorCurvature.two_is_small,
    ``FourColor.NativeTriangleInteriorCurvature.adjacent_threes_are_small,
    ``FourColor.NativeTriangleInteriorCurvature.boundary_degree_lower,
    ``FourColor.NativeTriangleInteriorCurvature.exact_curvature,
    ``FourColor.NativeTriangleInteriorCurvature.five_inside,
    ``FourColor.NativeTriangleInteriorCurvature.odd_bound,
    ``FourColor.NativeTriangleInteriorCurvature.paired_budgets]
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
    if root == ``FourColor.NativeTriangleInteriorCurvature.paired_budgets then
      for required in [``FourColor.EulerianSphere.curvature,
          ``FourColor.NativeThreeStar.sphere_reduced,
          ``FourColor.NativeThreeStar.degree_loss,
          ``FourColor.NativeTriangleInteriorCurvature.adjacent_threes_are_small] do
        unless seen.contains required do
          throwError m!"Missing actual cap geometry in {root}: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Triangle-cap interior curvature: {roots.length} roots; \
    {all.toList.length} declarations. Standard axioms only. Every simple \
    minimum-three triangular cap with more than four vertices and \
    five/six interior has at least five interior pentagons. An independently \
    supplied joint interior budget of fifteen admits both caps within \
    twelve odd vertices outside their marked cores. Separating-triangle \
    supply, source budget transport and induction closure remain separate."
