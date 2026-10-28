import MettapediaFourColor.R106DegreeRepair
import Lean.Util.CollectAxioms

/-!
# Audit of R106 prescribed-degree generator sharing

Native degree counts, interior vertices, triangles, full selected edges and
all 1 repairs are checked. Each lower independent original repair is
forbidden; only the 1 retained generator certificates may occur.
-/

open Lean Elab Command FourColor

run_cmd do
  let env ← getEnv
  let contracts : List (Name × List Name) := [
    (``R106DegreeRepair.prescribed210,
      []),
    (``R106DegreeRepair.interior210,
      []),
    (``R106DegreeRepair.prescribed297,
      []),
    (``R106DegreeRepair.interior297,
      []),
    (``R106DegreeInputs.numbered210,
      [``R106DegreeInputs.program210]),
    (``R106DegreeRepair.triangle210_297,
      []),
    (``R106DegreeRepair.reducible210,
      [``R106DegreeInputs.valid210, ``R106DegreeRepair.source210,
       ``R106DegreeRepair.insertion210_297, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift, ``KempeBoundaryReflection.transport_reverse])]
  let forbidden := [
    `sorryAx, `Lean.ofReduceBool,
    `FourColor.fourColorTheorem, `FourColor.CompositionalComplete,
    `FourColor.WheelComplete, `FourColor.SkeletonComplete,
    `FourColor.reducible_all, `FourColor.Bulk.Cfg209,
    `FourColor.Bulk.Hyb209, `FourColor.WheelRepairData,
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
        throwError m!"Missing shared native descent argument in {root}: {name}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  let repairs := all.toList.filter fun name => match name with
    | .str stem "reducible" => stem.toString.startsWith "FourColor.Bulk.Cfg" ||
        stem.toString.startsWith "FourColor.Bulk.Hyb"
    | _ => false
  let expected := [
    ``Bulk.Cfg296.reducible]
  unless repairs.length == expected.length && expected.all repairs.contains do
    throwError m!"Unexpected retained base repairs: {repairs}"
  logInfo m!"R106 degree family: {contracts.length} roots; \
    {all.toList.length} declarations; {repairs.length} original base repairs, standard axioms."
