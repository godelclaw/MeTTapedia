import MettapediaFourColor.LocalLadderEndpoint
import MettapediaFourColor.LocalLadderBest
import Lean.Util.CollectAxioms

/-! Independent trust audit for the unrestricted ladder obstruction. -/

open Lean Elab Command
open FourColor.Augment.Local

private def forbidden (n : Name) : Bool :=
  [`FourColor.fourColorTheorem, `FourColor.BasicFourColor,
   `FourColor.ClassicalAssembly, `FourColor.CompositionalComplete,
   `FourColor.TriangleChainComplete, `FourColor.Present, `FourColor.Reduce,
   `FourColor.Discharge, `FourColor.Bulk, `FourColor.Configurations,
   `FourColor.theConfigs, `FourColor.theDrules, `FourColor.reducible_all,
   `FourColor.Hypermap.MinimalCounterExample].any (·.isPrefixOf n)

run_cmd do
  let roots := [``Ladder.separation, ``Ladder.start_not_peak, ``Ladder.Best.finish]
  let env ← getEnv
  let mut seen : NameSet := {}
  for root in roots do
    let mut todo := [root]
    while !todo.isEmpty do
      let n := todo.head!
      todo := todo.tail!
      if !seen.contains n then
        seen := seen.insert n
        if forbidden n then
          throwError m!"Forbidden dependency in {root}: {n}"
        if let some declaration := env.find? n then
          todo := declaration.getUsedConstantsAsSet.toList ++ todo
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
  logInfo m!"Ladder claims: {seen.toList.length} declarations, standard axioms only."
