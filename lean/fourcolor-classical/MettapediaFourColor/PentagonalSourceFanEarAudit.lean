import MettapediaFourColor.PentagonalSourceFanEarAdmission
import Lean.Util.CollectAxioms

/-! Audit exact fan adjacency, the supplied actual ear and its admission consumer. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let geometric := [``FourColor.NativeSecondaryRemoteEar.form,
    ``FourColor.NativeSecondaryRemoteEar.form_strict,
    ``FourColor.FanHoleStar.edge_reflected_complete,
    ``FourColor.FiveCycleFanAdjacency.adjacency,
    ``FourColor.PentagonalSourceFanEar.inner_degree,
    ``FourColor.PentagonalSourceFanEar.last_degree,
    ``FourColor.PentagonalSourceFanEar.neighbours,
    ``FourColor.PentagonalSourceFanEar.ear_source,
    ``FourColor.PentagonalSourceFanEar.ear_target,
    ``FourColor.PentagonalSourceFanEar.three,
    ``FourColor.PentagonalSourceFanEar.first_neighbour,
    ``FourColor.PentagonalSourceFanEar.profile,
    ``FourColor.PentagonalSourceFanEar.different,
    ``FourColor.PentagonalSourceFanEar.far,
    ``FourColor.PentagonalSourceFanEar.low_degree,
    ``FourColor.PentagonalSourceFanEar.low_near,
    ``FourColor.PentagonalSourceFanEar.remote,
    ``FourColor.PentagonalSourceFanEar.label_injective,
    ``FourColor.PentagonalSourceFanEar.odd_bound,
    ``FourColor.PentagonalSourceFanEar.upper,
    ``FourColor.PentagonalSourceFanEar.normalized,
    ``FourColor.PentagonalSourceFanEar.strict_source]
  let roots := geometric ++ [``FourColor.PentagonalSourceFanEar.colourable]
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
    unless env.contains root do throwError m!"Missing actual fan-ear root: {root}"
    let mut todo := [root]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let name := todo.head!
      todo := todo.tail!
      if !seen.contains name then
        seen := seen.insert name
        all := all.insert name
        if forbidden.any (·.isPrefixOf name) then
          throwError m!"Forbidden actual fan-ear dependency in {root}: {name}"
        if let some declaration := env.find? name then
          todo := declaration.getUsedConstantsAsSet.toList ++ todo
    if geometric.contains root then
      if seen.contains ``FourColor.NativeTwoSeamContinuation.Smaller then
        throwError m!"Geometric actual fan-ear root assumes native induction: {root}"
    if root == ``FourColor.PentagonalSourceFanEar.normalized then
      for required in [``FourColor.NativeSecondaryRemoteEar.form,
          ``FourColor.NativeSecondaryRemoteEar.supplied,
          ``FourColor.PentagonalSourceFanEar.profile,
          ``FourColor.PentagonalSourceFanEar.remote,
          ``FourColor.PentagonalSourceFanEar.odd_bound,
          ``FourColor.PentagonalSourceFanEar.upper,
          ``FourColor.FiveCycleFanAdjacency.adjacency] do
        unless seen.contains required do
          throwError m!"Missing supplied actual fan-ear obligation: {required}"
    if root == ``FourColor.PentagonalSourceFanEar.colourable then
      unless seen.contains ``FourColor.NativeTwoSeamContinuation.Smaller do
        throwError "Expected explicit parent native induction dependency is absent"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected actual fan-ear axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Actual source fan-ear admission: {roots.length} roots, \
    {all.toList.length} declarations, standard axioms only; geometric \
    roots exclude both unfinished induction interfaces."
