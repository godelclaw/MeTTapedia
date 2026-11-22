import MettapediaFourColor.TwoTipRepeatedExtraDisks
import Lean.Util.CollectAxioms

/-! Dependency audit of actual quadrilateral disks and the two-shore consumer. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.ConnectedSeparatorShore.connected_both,
    ``FourColor.InducedFourCycleShores.connected,
    ``FourColor.InducedFourCycleShores.proper,
    ``FourColor.TwoTipRepeatedExtraShores.cycle,
    ``FourColor.TwoTipRepeatedExtraShores.supplied,
    ``FourColor.NativeFourSideFaces.period,
    ``FourColor.NativeFourSideFaces.orbit,
    ``FourColor.NativeFourSideBoundary.outer_card,
    ``FourColor.NativeFourSideBoundary.outer_simple,
    ``FourColor.NativeFourSideBoundary.inner_triangles,
    ``FourColor.NativeShoreDartBudget.omitted_vertex,
    ``FourColor.FourCycleNativeDisk.graphIso,
    ``FourColor.FourCycleNativeDisk.connected,
    ``FourColor.FourCycleNativeDisk.simple,
    ``FourColor.FourCycleNativeDisk.disk,
    ``FourColor.FourCycleNativeDisk.interior_degree,
    ``FourColor.FourCycleNativeDisk.shoreColouring,
    ``FourColor.FourCycleNativeDisk.strict_darts,
    ``FourColor.FourCycleNativeDisk.boundary_budget,
    ``FourColor.TwoTipRepeatedExtraDisks.supplied]
  let forbidden := [`sorryAx, `Lean.ofReduceBool,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.TriangleChainComplete,
    `FourColor.Present, `FourColor.Reduce, `FourColor.Configurations,
    `FourColor.theConfig, `FourColor.theRedpart, `FourColor.Discharge,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `FourColor.P2Replay62, `FourColor.Hypermap.MinimalCounterExample,
    `FourColor.GraphBackedVertexMinimalTaitCounterexample,
    `FourColor.checkCert_sound, `FourColor.check_reducible_valid,
    `FourColor.reducibility, `FourColor.reducible_all,
    `FourColor.NativeTwoSeamContinuation.Smaller,
    `FourColor.NativeSourceReturnFrontier.SourceSmaller]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut all : NameSet := {}
  for root in roots do
    unless env.contains root do throwError m!"Missing quadrilateral disk root: {root}"
    let mut todo := [root]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let name := todo.head!
      todo := todo.tail!
      if !seen.contains name then
        seen := seen.insert name
        all := all.insert name
        if forbidden.any (·.isPrefixOf name) then
          throwError m!"Forbidden quadrilateral disk dependency in {root}: {name}"
        if let some declaration := env.find? name then
          todo := declaration.getUsedConstantsAsSet.toList ++ todo
    if root == ``FourColor.FourCycleNativeDisk.disk then
      for required in [``FourColor.NativeFaceSidePlanarity.euler,
          ``FourColor.NativeFourSideBoundary.outer_simple,
          ``FourColor.NativeFourSideBoundary.inner_triangles,
          ``FourColor.InducedFourCycleShores.connected] do
        unless seen.contains required do
          throwError m!"Missing actual disk geometry: {required}"
    if root == ``FourColor.FourCycleNativeDisk.boundary_budget then
      unless seen.contains ``FourColor.NativeShoreDartBudget.omitted_vertex do
        throwError "The boundary budget must count omitted actual darts."
    if root == ``FourColor.TwoTipRepeatedExtraDisks.supplied then
      for required in [``FourColor.FourCycleNativeDisk.disk,
          ``FourColor.FourCycleNativeDisk.boundary_budget,
          ``FourColor.NativeSphericalCycleCut.exists_cut] do
        unless seen.contains required do
          throwError m!"Missing two-shore geometric supplier: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected quadrilateral disk axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Quadrilateral shores: {roots.length} roots, {all.toList.length} \
    declarations, standard axioms only. Actual induced four-cycles supply \
    connected proper native triangular disks with simple four-sided outer \
    faces. Both repeated-extra shores omit at least ten source darts. \
    Generic filled-cap admission and the universal induction remain open."
