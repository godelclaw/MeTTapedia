import MettapediaFourColor.PentagonalSourceFanAdmissionControl
import Lean.Util.CollectAxioms

/-! Audit exact source-ordered fan degrees and the actual raw-admission obstruction. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.FiveCycleFanDegree.spoke_reading,
    ``FourColor.FiveCycleFanDegree.adjacent_count,
    ``FourColor.FiveCycleFanDegree.at_port,
    ``FourColor.FiveCycleFanDegree.interior,
    ``FourColor.FiveCycleFanDegree.root_degree,
    ``FourColor.FiveCycleFanDegree.root_upper,
    ``FourColor.FiveCycleFanDegree.minimum,
    ``FourColor.FiveCycleFanDegree.upper_except,
    ``FourColor.PentagonalSourceFanAdmissionControl.cone_secondary,
    ``FourColor.PentagonalSourceFanAdmissionControl.seven_at_core,
    ``FourColor.PentagonalSourceFanAdmissionControl.seven_at_secondary,
    ``FourColor.PentagonalSourceFanAdmissionControl.three_at_ear,
    ``FourColor.PentagonalSourceFanAdmissionControl.no_marker,
    ``FourColor.PentagonalSourceFanAdmissionControl.minimum,
    ``FourColor.PentagonalSourceFanAdmissionControl.upper_except,
    ``FourColor.PentagonalSourceFanAdmissionControl.strict_darts,
    ``FourColor.PentagonalSourceFanAdmissionControl.actual_obstruction]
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
    `FourColor.NativeSourceReturnFrontier.SourceSmaller,
    `FourColor.NativeFivePortSourceColouring,
    `FourColor.NativeSevenOdd.colourable, `FourColor.NativeEightOdd.colourable]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut all : NameSet := {}
  for root in roots do
    unless env.contains root do throwError m!"Missing source-fan root: {root}"
    let mut todo := [root]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let name := todo.head!
      todo := todo.tail!
      if !seen.contains name then
        seen := seen.insert name
        all := all.insert name
        if forbidden.any (·.isPrefixOf name) then
          throwError m!"Forbidden source-fan dependency in {root}: {name}"
        if let some declaration := env.find? name then
          todo := declaration.getUsedConstantsAsSet.toList ++ todo
    if root == ``FourColor.FiveCycleFanDegree.at_port then
      for required in [``FourColor.FiveCyclePairOrder.orientations,
          ``FourColor.FanHoleStar.degree_balance,
          ``FourColor.FiveCycleFanDegree.adjacent_count] do
        unless seen.contains required do
          throwError m!"Missing actual ordered-degree dependency: {required}"
    if root == ``FourColor.PentagonalSourceFanAdmissionControl.actual_obstruction then
      for required in [``FourColor.PentagonalSourceFanAdmissionControl.seven_at_core,
          ``FourColor.PentagonalSourceFanAdmissionControl.seven_at_secondary,
          ``FourColor.PentagonalSourceFanAdmissionControl.three_at_ear,
          ``FourColor.PentagonalSourceFanAdmissionControl.no_marker,
          ``FourColor.PentagonalSourceFanAdmissionControl.minimum,
          ``FourColor.FiveCycleFanFillings.spherical,
          ``FourColor.FiveCycleFanFillings.strict_darts] do
        unless seen.contains required do
          throwError m!"Missing actual raw-admission obligation: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected source-fan axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Source-ordered fan degrees: {roots.length} roots, \
    {all.toList.length} declarations, standard axioms only. Both orientations, \
    exact boundary and interior degrees, minimum three and the two possible \
    high vertices are geometric. The actual source fan admits no raw \
    single-core marker. Colourability, successful normalization and original \
    five/six-source ancestry are not inferred from that obstruction."
