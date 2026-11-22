import MettapediaFourColor.TwoTipFanCarrier
import Lean.Util.CollectAxioms

/-! Dependency audit of the joint two-tip repair and its literal planar carrier. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.SingletonKempeRecolour.recolour,
    ``FourColor.TwoTipFanPreparation.prepare,
    ``FourColor.TwoTipPairedFan.reconstruct,
    ``FourColor.TwoTipPairedFanRepair.repair,
    ``FourColor.TwoTipFanQuotient.exteriorColor,
    ``FourColor.TwoTipFanQuotient.reconstruct,
    ``FourColor.TwoTipFanQuotient.cluster_connected,
    ``FourColor.TwoTipFanQuotient.strict_darts,
    ``FourColor.TwoTipFanCarrier.planar_and_faithful,
    ``FourColor.TwoTipFanCarrier.smaller_geometry,
    ``FourColor.TwoTipFanCarrier.reconstruct]
  let forbidden := [`sorryAx, `Lean.ofReduceBool,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.TriangleChainComplete,
    `FourColor.Bulk, `FourColor.Present, `FourColor.Reduce,
    `FourColor.Configurations, `FourColor.theConfig, `FourColor.theRedpart,
    `FourColor.Discharge, `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `FourColor.P2Replay62, `FourColor.Hypermap.MinimalCounterExample,
    `FourColor.GraphBackedVertexMinimalTaitCounterexample,
    `FourColor.checkCert_sound, `FourColor.check_reducible_valid,
    `FourColor.reducibility, `FourColor.reducible_all,
    `FourColor.NativeTwoSeamContinuation.Smaller,
    `FourColor.NativeSourceReturnFrontier.SourceSmaller]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut all : NameSet := {}
  for root in roots do
    unless env.contains root do throwError m!"Missing joint repair theorem: {root}"
    let mut todo := [root]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let name := todo.head!
      todo := todo.tail!
      if !seen.contains name then
        seen := seen.insert name
        all := all.insert name
        if forbidden.any (·.isPrefixOf name) then
          throwError m!"Forbidden joint repair dependency in {root}: {name}"
        if let some declaration := env.find? name then
          todo := declaration.getUsedConstantsAsSet.toList ++ todo
    if root == ``FourColor.TwoTipFanCarrier.reconstruct then
      for required in [``FourColor.TwoTipPairedFan.reconstruct,
          ``FourColor.TwoTipFanPreparation.prepare,
          ``FourColor.SingletonKempeRecolour.recolour,
          ``FourColor.TwoTipFanQuotient.cluster_connected,
          ``FourColor.SingleClusterCarrier.planar_and_faithful,
          ``FourColor.QuotientDartColoring.coloring] do
        unless seen.contains required do
          throwError m!"Missing actual joint repair or carrier construction: {required}"
    if root == ``FourColor.TwoTipFanCarrier.smaller_geometry then
      unless seen.contains ``FourColor.TwoTipFanQuotient.strict_darts do
        throwError "Missing actual strict dart descent"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected joint repair axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Joint two-tip repair: {roots.length} roots, {all.toList.length} declarations. \
    Standard axioms only. Arbitrary paired lengths share one complete exterior \
    and at most one physical exchange. The actual carrier is planar and strictly \
    smaller under its explicit geometric hypotheses. Universal occurrence supply \
    and recursive admission remain open. No completed Four Colour theorem, \
    original certificates, discharging or recursive colouring hypotheses are used."
