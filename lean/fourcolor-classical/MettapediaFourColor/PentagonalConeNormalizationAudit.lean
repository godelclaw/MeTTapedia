import MettapediaFourColor.PentagonalSourceConeNormalization
import MettapediaFourColor.PentagonalAdmissionRepair
import MettapediaFourColor.PentagonalSourceConeColouring
import Lean.Util.CollectAxioms

/-! Audit the geometrically supplied cone normalization and its source control. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let geometric := [``FourColor.NativeCoveredFourContinuation.opposite_remote,
    ``FourColor.NativeCoveredFourContinuation.remote_minimum,
    ``FourColor.NativeCoveredFourContinuation.normalized,
    ``FourColor.NativeCoveredFourContinuation.strict_normalized,
    ``FourColor.NativeFourLowCurvature.budget,
    ``FourColor.NativeFourLowCurvature.twelve,
    ``FourColor.FourStarOppositeNonedge.opposite,
    ``FourColor.FiveCycleConeCoveredRemote.lower,
    ``FourColor.FiveCycleConeFoldContinuation.legal,
    ``FourColor.FiveCycleConeFoldContinuation.covered,
    ``FourColor.FiveCycleConeFoldContinuation.odd_budget,
    ``FourColor.FiveCycleConeFoldContinuation.strict_normalized,
    ``FourColor.FiveCycleConeFoldContinuation.normalized,
    ``FourColor.PentagonalSourceConeNormalization.kept_core,
    ``FourColor.PentagonalSourceConeNormalization.kept_low,
    ``FourColor.PentagonalSourceConeNormalization.port_degree,
    ``FourColor.PentagonalSourceConeNormalization.core_degree,
    ``FourColor.PentagonalSourceConeNormalization.low_degree,
    ``FourColor.PentagonalSourceConeNormalization.supplied,
    ``FourColor.PentagonalSourceConeNormalization.strict_child]
  let closed := [``FourColor.NativeSecondaryEightColouring.colourable,
    ``FourColor.PentagonalAdmissionRepair.neighbours,
    ``FourColor.PentagonalAdmissionRepair.legal,
    ``FourColor.PentagonalAdmissionRepair.remote,
    ``FourColor.PentagonalAdmissionRepair.odd_apex,
    ``FourColor.PentagonalAdmissionRepair.colourable,
    ``FourColor.PentagonalSourceConeColouring.edge_check,
    ``FourColor.PentagonalSourceConeColouring.port_check,
    ``FourColor.PentagonalSourceConeColouring.preserves,
    ``FourColor.PentagonalSourceConeColouring.colourable]
  let roots := geometric ++ closed ++ [``FourColor.NativeCoveredFourContinuation.colourable,
    ``FourColor.FiveCycleConeFoldContinuation.colourable,
    ``FourColor.PentagonalSourceConeNormalization.colourable]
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
    `FourColor.NativeSourceReturnFrontier.SourceSmaller]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut all : NameSet := {}
  for root in roots do
    unless env.contains root do throwError m!"Missing cone normalization root: {root}"
    let mut todo := [root]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let name := todo.head!
      todo := todo.tail!
      if !seen.contains name then
        seen := seen.insert name
        all := all.insert name
        if forbidden.any (·.isPrefixOf name) then
          throwError m!"Forbidden cone normalization dependency in {root}: {name}"
        if let some declaration := env.find? name then
          todo := declaration.getUsedConstantsAsSet.toList ++ todo
    if geometric.contains root || closed.contains root then
      if seen.contains ``FourColor.NativeTwoSeamContinuation.Smaller then
        throwError m!"Geometric normalization assumes native induction in {root}"
    if root == ``FourColor.PentagonalSourceConeNormalization.supplied then
      for required in [``FourColor.PentagonalSourceConeNormalization.kept_core,
          ``FourColor.PentagonalSourceConeNormalization.kept_low,
          ``FourColor.FiveCycleConeFoldContinuation.normalized,
          ``FourColor.FiveCycleConeCoveredRemote.lower,
          ``FourColor.NativeFourLowCurvature.twelve] do
        unless seen.contains required do
          throwError m!"Missing supplied cone-normalization dependency: {required}"
    if root == ``FourColor.PentagonalAdmissionRepair.colourable then
      for required in [``FourColor.NativeSecondaryEightColouring.colourable,
          ``FourColor.NativeEightOdd.colourable,
          ``FourColor.NativeSecondaryCoreFold.strict_operation] do
        unless seen.contains required do
          throwError m!"Missing closed cone-repair dependency: {required}"
    if root == ``FourColor.PentagonalSourceConeColouring.colourable then
      for required in [``FourColor.PentagonalAdmissionRepair.colourable,
          ``FourColor.PentagonalSourceConeColouring.preserves,
          ``FourColor.PentagonalSourceConeColouring.edge_check,
          ``FourColor.PentagonalSourceConeColouring.port_check] do
        unless seen.contains required do
          throwError m!"Missing whole source-cone transport dependency: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected cone normalization axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Supplied pentagonal normalization: {roots.length} roots, \
    {all.toList.length} declarations, standard axioms only. The geometric \
    supplier, actual source-control admission and independent colourings \
    of both literal and actual source cones do not assume native induction. \
    Three explicit colouring consumers retain that hypothesis. \
    Universal cap supply and original five/six-source ancestry remain open."
