import MettapediaFourColor.PentagonalSourceAdmissionControl
import Lean.Util.CollectAxioms

/-! Audit the actual source-derived cap and its failed remote-degree premise. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.PentagonalSourceAdmissionControl.tag_step,
    ``FourColor.PentagonalSourceAdmissionControl.boundary_check,
    ``FourColor.PentagonalSourceAdmissionControl.cut,
    ``FourColor.PentagonalSourceAdmissionControl.source_minimum,
    ``FourColor.PentagonalSourceAdmissionControl.source_upper,
    ``FourColor.PentagonalSourceAdmissionControl.unfilled,
    ``FourColor.PentagonalSourceAdmissionControl.spherical,
    ``FourColor.PentagonalSourceAdmissionControl.minimum,
    ``FourColor.PentagonalSourceAdmissionControl.upper,
    ``FourColor.PentagonalSourceAdmissionControl.strict_darts,
    ``FourColor.PentagonalSourceAdmissionControl.remote_degree,
    ``FourColor.PentagonalSourceAdmissionControl.remote_failure,
    ``FourColor.PentagonalSourceAdmissionControl.actual_obstruction]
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
    unless env.contains root do throwError m!"Missing source-cap root: {root}"
    let mut todo := [root]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let name := todo.head!
      todo := todo.tail!
      if !seen.contains name then
        seen := seen.insert name
        all := all.insert name
        if forbidden.any (·.isPrefixOf name) then
          throwError m!"Forbidden source-cap dependency in {root}: {name}"
        if let some declaration := env.find? name then
          todo := declaration.getUsedConstantsAsSet.toList ++ todo
    if root == ``FourColor.PentagonalSourceAdmissionControl.actual_obstruction then
      for required in [``FourColor.PentagonalSourceAdmissionControl.boundary_check,
          ``FourColor.PentagonalSourceAdmissionControl.cut,
          ``FourColor.FiveCycleNativeCone.spherical,
          ``FourColor.FiveCycleConeDegree.minimum,
          ``FourColor.FiveCycleConeDegree.off_core_upper,
          ``FourColor.FiveCycleNativeCone.strict_darts,
          ``FourColor.PentagonalSourceAdmissionControl.remote_degree] do
        unless seen.contains required do
          throwError m!"Missing actual source-cone bridge: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected source-cap axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Actual source-derived cap obstruction: {roots.length} roots, \
    {all.toList.length} declarations, standard axioms only. A checked face \
    cut of the literal two-tip source constructs the actual generic sphere \
    with strict source darts, minimum four and off-core upper bound six. \
    Its remote source port has degree four. Original five/six-source \
    ancestry and uniform normalization remain open."
