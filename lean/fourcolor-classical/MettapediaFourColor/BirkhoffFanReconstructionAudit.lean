import MettapediaFourColor.FiveCycleNativeFanReconstruction
import Lean.Util.CollectAxioms

/-! Audit actual fan-family reconstruction without paired-cap assumptions. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.BirkhoffFanBasis.checked,
    ``FourColor.BirkhoffFanJointColouring.basis_witness,
    ``FourColor.BirkhoffFanJointColouring.compatible,
    ``FourColor.FiveCycleNativeReconstruction.glue,
    ``FourColor.FiveCycleNativeFanReconstruction.reconstruct]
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
    `FourColor.PairHoleStar, `FourColor.FiveCyclePairFillings,
    `FourColor.NativeTwoSeamContinuation.Smaller,
    `FourColor.NativeSourceReturnFrontier.SourceSmaller]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut all : NameSet := {}
  for root in roots do
    unless env.contains root do throwError m!"Missing fan-family root: {root}"
    let mut todo := [root]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let name := todo.head!
      todo := todo.tail!
      if !seen.contains name then
        seen := seen.insert name
        all := all.insert name
        if forbidden.any (·.isPrefixOf name) then
          throwError m!"Forbidden fan-family dependency in {root}: {name}"
        if let some declaration := env.find? name then
          todo := declaration.getUsedConstantsAsSet.toList ++ todo
    if root == ``FourColor.FiveCycleNativeFanReconstruction.reconstruct then
      for required in [``FourColor.BirkhoffFanBasis.checked,
          ``FourColor.BirkhoffFanJointColouring.compatible,
          ``FourColor.FiveCycleFanFillings.sourceColour,
          ``FourColor.FiveCycleFanFillings.root_different,
          ``FourColor.FiveCycleOrderedInterface.closed] do
        unless seen.contains required do
          throwError m!"Missing actual fan-family dependency: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected fan-family axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Fan-family reconstruction: {roots.length} roots, \
    {all.toList.length} declarations, standard axioms only. The whole \
    existing fan/cone family supplies joint complete witnesses, without \
    paired-cap assumptions, global colouring minimality or either unfinished \
    induction interface. Child admission remains separate."
