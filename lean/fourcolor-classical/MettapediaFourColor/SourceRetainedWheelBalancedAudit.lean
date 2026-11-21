import MettapediaFourColor.SourceRetainedWheelBalanced
import Lean.Util.CollectAxioms

/-! Audit of geometric footprint supply and closed original-source consumers. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.ProperSixRegionDensity.bound,
    ``FourColor.SourceTightRegionComponent.outside_connected,
    ``FourColor.SourceTightRegionComponent.edge_partition,
    ``FourColor.SourceTightRegionComponent.colourable_or_connected,
    ``FourColor.CoreWheelFootprint.free_injective,
    ``FourColor.CoreWheelFootprint.footprint_card,
    ``FourColor.CoreWheelFootprint.two_contacts,
    ``FourColor.SourceEarHingeBudget.exterior_total,
    ``FourColor.SourceEarHingeBudget.hinge_count,
    ``FourColor.SourceEarHingeBudget.interior_lower,
    ``FourColor.SourceWheelInteriorComponent.component_count,
    ``FourColor.SourceBoundaryTightInterior.colourable_or_tight,
    ``FourColor.SourceRetainedWheelBalanced.at_balance,
    ``FourColor.SourceRetainedWheelBalanced.four_ears,
    ``FourColor.SourceRetainedWheelBalanced.five_ears_at_most_two,
    ``FourColor.SourceRetainedWheelBalanced.remaining_cases]
  let consumers := [``FourColor.SourceRetainedWheelBalanced.at_balance,
    ``FourColor.SourceRetainedWheelBalanced.four_ears,
    ``FourColor.SourceRetainedWheelBalanced.five_ears_at_most_two,
    ``FourColor.SourceRetainedWheelBalanced.remaining_cases]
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
      for required in [``FourColor.CoreWheelFootprint.free_injective,
          ``FourColor.CoreWheelFootprint.footprint_card,
          ``FourColor.SourceEarHingeBudget.interior_lower,
          ``FourColor.SourceTightRegionComponent.colourable_or_connected,
          ``FourColor.SourceBoundaryTightInterior.colourable_or_tight,
          ``FourColor.SourceTightFivePentagonRegion.colourable_or_bound,
          ``FourColor.SourceSmallCurvatureRegion.bound,
          ``FourColor.NativeFivePortSourceColouring.colourable_of_cut] do
        unless seen.contains required do
          throwError m!"Missing geometric or complete-reconstruction dependency: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Retained wheel balance: {roots.length} roots, \
    {all.toList.length} declarations, standard axioms only. Actual footprint \
    and hinge supply close complete original-source colouring consumers for \
    four ears with at most four absorbed pentagons and five ears with at \
    most two. No recursive colouring premise, complete theorem, original \
    certificates, discharging or minimality. Five ears with three to five \
    absorbed pentagons, universal induction and independent bases remain open."

#check FourColor.SourceRetainedWheelBalanced.at_balance
#check FourColor.SourceRetainedWheelBalanced.remaining_cases
