import MettapediaFourColor.NativeSecondaryCoreFold
import Lean.Util.CollectAxioms

/-! Dependency audit of secondary-core absorption and its closed consumer. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.NativeSecondaryCoreFold.upper,
    ``FourColor.NativeSecondaryCoreFold.strict_operation,
    ``FourColor.NativeSecondaryCoreFold.colourable,
    ``FourColor.NativeSecondaryCoreFold.legal_of_chord,
    ``FourColor.NativeSecondaryCoreFold.colourable_of_chord]
  let forbidden := [`sorryAx, `Lean.ofReduceBool,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.TriangleChainComplete,
    `FourColor.Bulk, `FourColor.Present, `FourColor.Configurations,
    `FourColor.theConfig, `FourColor.theRedpart, `FourColor.Discharge,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `FourColor.P2Replay62, `FourColor.Hypermap.MinimalCounterExample,
    `FourColor.ReferenceEvenWheelExclusion, `FourColor.ReferenceSixStarSupply,
    `FourColor.NativeSourceReturnFrontier.SourceSmaller,
    `FourColor.NativeTwoSeamContinuation.Smaller]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut all : NameSet := {}
  for root in roots do
    let some _ := env.find? root | throwError m!"Missing theorem: {root}"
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
    if root == ``FourColor.NativeSecondaryCoreFold.colourable_of_chord then
      for required in [``FourColor.NativeSecondaryCoreFold.upper,
          ``FourColor.EulerianFourStarSupply.legal_pair,
          ``FourColor.NativeCoreFourUpper.degree_balance,
          ``FourColor.EulerianFourStar.sphere_reduced,
          ``FourColor.EulerianFourStar.reduced_strict_darts,
          ``FourColor.NativeCoreFourFold.remote_minimum,
          ``FourColor.NativeCoreParity.four_budget_exact,
          ``FourColor.NativeSevenOdd.colourable,
          ``FourColor.FourFoldFourColouring.reconstruct] do
        unless seen.contains required do
          throwError m!"Missing geometric or reconstruction obligation: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Secondary-core fold: {roots.length} roots; {all.toList.length} declarations. \
    Standard axioms only. The chord supplies the legal actual fold, two \
    erased incidences discharge the secondary exception, and the odd \
    opposite vertex pays entry into the closed seven-odd induction. \
    Complete reconstruction and strict actual descent are retained. \
    Universal saturated supply and the original five/six theorem remain open."

#check FourColor.NativeSecondaryCoreFold.colourable_of_chord
