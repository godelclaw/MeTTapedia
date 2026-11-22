import MettapediaFourColor.NativeSecondaryRemoteEar
import Lean.Util.CollectAxioms

/-! Audit the remote-ear admission operation and its explicit induction consumer. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let geometric := [``FourColor.NativeSecondaryRemoteEar.core_away,
    ``FourColor.NativeSecondaryRemoteEar.odd_budget,
    ``FourColor.NativeSecondaryRemoteEar.minimum,
    ``FourColor.NativeSecondaryRemoteEar.upper,
    ``FourColor.NativeSecondaryRemoteEar.remote,
    ``FourColor.NativeSecondaryRemoteEar.low,
    ``FourColor.NativeSecondaryRemoteEar.supplied]
  let roots := geometric ++ [``FourColor.NativeSecondaryRemoteEar.colourable]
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
    unless env.contains root do throwError m!"Missing remote-ear root: {root}"
    let mut todo := [root]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let name := todo.head!
      todo := todo.tail!
      if !seen.contains name then
        seen := seen.insert name
        all := all.insert name
        if forbidden.any (·.isPrefixOf name) then
          throwError m!"Forbidden remote-ear dependency in {root}: {name}"
        if let some declaration := env.find? name then
          todo := declaration.getUsedConstantsAsSet.toList ++ todo
    if geometric.contains root then
      if seen.contains ``FourColor.NativeTwoSeamContinuation.Smaller then
        throwError m!"Geometric remote-ear supplier assumes native induction: {root}"
    if root == ``FourColor.NativeSecondaryRemoteEar.supplied then
      for required in [``FourColor.NativeSecondaryRemoteEar.odd_budget,
          ``FourColor.NativeSecondaryRemoteEar.minimum,
          ``FourColor.NativeSecondaryRemoteEar.upper,
          ``FourColor.NativeSecondaryRemoteEar.remote,
          ``FourColor.NativeSecondaryRemoteEar.low,
          ``FourColor.NativeThreeStar.sphere_reduced,
          ``FourColor.NativeThreeStar.dart_count,
          ``FourColor.NativeThreeStar.reconstruct] do
        unless seen.contains required do
          throwError m!"Missing actual remote-ear obligation: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected remote-ear axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Secondary remote-ear normalization: {roots.length} roots, \
    {all.toList.length} declarations, standard axioms only. Seven geometric \
    roots supply actual admission, a non-increasing odd budget, six fewer \
    darts and complete reconstruction without either unfinished induction \
    interface. The colouring consumer explicitly retains native induction. \
    Universal geometric occurrence supply remains open."
