import MettapediaFourColor.StripCoreColourObstruction
import Lean.Util.CollectAxioms

open Lean Elab Command FourColor.StripCoreColourObstruction

run_cmd do
  let env ← getEnv
  let contracts : List (Name × List Name) := [
    (``cyclic, []), (``triangular, []), (``connected, []), (``darts, []),
    (``planar, [``cyclic, ``triangular, ``connected, ``darts]),
    (``same_core_stars, []), (``core_profile, []), (``exterior_degree_four, []),
    (``no_equal_rails, []), (``all_core_colours, [``no_equal_rails]),
    (``no_two_core_literal_fill, [``all_core_colours]),
    (``deletion, []), (``initial_two_core, []), (``native_field_eval, []),
    (``native_initial_cannot_fill, [``no_two_core_literal_fill, ``initial_two_core]),
    (``physical_step, []), (``repair_history, [``physical_step]),
    (``repair_length, []), (``whole, []), (``literal_finish, [])]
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
        throwError m!"Missing geometric or repair dependency in {root}: {name}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Strip core colour obstruction: {contracts.length} roots; \
    {all.toList.length} declarations; actual sphere and two component switches; \
    zero original repair certificates, standard axioms."
