import MettapediaFourColor.JointComponentUpdateHistory
import Lean.Util.CollectAxioms

open Lean Elab Command FourColor
open JointComponentUpdateObstruction JointComponentUpdateHistory

run_cmd do
  let env ← getEnv
  let contracts : List (Name × List Name) := [
    (``deletionA, []), (``deletionB, []),
    (``planarA, []), (``planarB, []),
    (``same_core_stars, []), (``core_profile, []), (``same_old_field, []),
    (``physicalStepA, []), (``physicalStepB, []),
    (``same_observation, [``linkedA, ``linkedB]),
    (``different_connection, [``linkedA, ``linkedB]),
    (``no_update_function, [``same_observation, ``different_connection]),
    (``physical_counterexample, [``planarA, ``planarB, ``physicalStepA,
      ``physicalStepB, ``no_update_function]),
    (``historyA, [``physicalStepA, ``secondStepA]),
    (``historyB, [``physicalStepB, ``secondStepB]),
    (``lengthA, []), (``lengthB, []),
    (``no_literal_restoreA, [``sees_all_coloursA]),
    (``no_literal_restoreB, [``sees_all_coloursB]),
    (``no_two_step_boundary_update, [``same_observation, ``different_output]),
    (``physical_two_step_counterexample, [``planarA, ``planarB, ``same_core_stars,
      ``core_profile, ``historyA, ``historyB, ``no_two_step_boundary_update])]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.Bulk,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.WheelComplete,
    `FourColor.SkeletonComplete, `FourColor.reducible,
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
        throwError m!"Missing physical update dependency in {root}: {name}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Joint component update: {contracts.length} roots; \
    {all.toList.length} declarations; actual spherical contexts and physical histories; \
    zero original repair certificates, standard axioms."
