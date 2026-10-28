import MettapediaFourColor.KempeBoundaryReflection
import Lean.Util.CollectAxioms

/-!
# Audit of joint boundary reflection

The signed chord parser and its full matching-language interpretation feed
reflection of the common exterior. No original repair certificate is used.
-/

open Lean Elab Command FourColor

run_cmd do
  let env ← getEnv
  let contracts : List (Name × List Name) := [
    (``KempeBoundaryReflection.matching_reflection,
      []),
    (``KempeBoundaryReflection.closed_reflected,
      [``KempeBoundaryReflection.matching_reflection]),
    (``KempeBoundaryReflection.graph_reverse_back,
      [``KempeBoundaryReflection.closed_reflected]),
    (``KempeBoundaryReflection.contract_reverse_back,
      [``KempeBoundaryReflection.graph_reverse_back]),
    (``KempeBoundaryReflection.transport_reverse,
      [``KempeBoundaryReflection.contract_reverse_back,
      ``BoundaryTriangleContractRepair.transport])]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.Bulk,
    `FourColor.fourColorTheorem, `FourColor.CompositionalComplete,
    `FourColor.WheelComplete, `FourColor.SkeletonComplete,
    `FourColor.reducible_all, `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData]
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
        throwError m!"Missing shared native descent argument in {root}: {name}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  let repairs := all.toList.filter fun name => match name with
    | .str stem "reducible" => stem.toString.startsWith "FourColor.Bulk.Cfg" ||
        stem.toString.startsWith "FourColor.Bulk.Hyb"
    | _ => false
  let expected : List Name := []
  unless repairs.length == expected.length && expected.all repairs.contains do
    throwError m!"Unexpected retained base repairs: {repairs}"
  logInfo m!"Joint boundary reflection: {contracts.length} roots; \
    {all.toList.length} declarations; {repairs.length} original base repairs, standard axioms."
