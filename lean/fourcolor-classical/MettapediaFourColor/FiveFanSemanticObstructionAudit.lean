import MettapediaFourColor.FiveFanSemanticObstruction
import Lean.Util.CollectAxioms

open Lean Elab Command FourColor.FiveFanSemanticObstruction

run_cmd do
  let env ← getEnv
  let contracts : List (Name × List Name) := [
    (``before_closed, []),
    (``before_nonempty, []),
    (``upper_contains_proper, []),
    (``upper_repairs, [``upper_contains_proper]),
    (``lower_empty, []),
    (``lower_not_repairs, [``lower_empty]),
    (``counterexample, [``before_closed, ``upper_repairs, ``lower_not_repairs]),
    (``no_closure_only_descent, [``before_closed, ``upper_repairs, ``lower_not_repairs])]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.Bulk,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.WheelComplete,
    `FourColor.SkeletonComplete, `FourColor.reducible_all,
    `FourColor.DiamondProfileData, `FourColor.WheelRepairData,
    `FourColor.ExceptionalRepairData]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut all : NameSet := {}
  for (root, required) in contracts do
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
    for name in required do
      unless seen.contains name do
        throwError m!"Missing counterexample dependency in {root}: {name}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Five-fan semantic control: {contracts.length} roots; \
    {all.toList.length} declarations; zero original repair certificates, standard axioms."
