import MettapediaFourColor.R209DegreeRepair
import Lean.Util.CollectAxioms

/-!
# Audit of R209 prescribed-degree generator sharing

Native degree counts, interior vertices, triangles, full selected edges and
all 2 repairs are checked. Each lower independent original repair is
forbidden; only the 1 retained generator certificates may occur.
-/

open Lean Elab Command FourColor

run_cmd do
  let env ← getEnv
  let contracts : List (Name × List Name) := [
    (``R209DegreeRepair.prescribed472,
      []),
    (``R209DegreeRepair.interior472,
      []),
    (``R209DegreeRepair.prescribed526,
      []),
    (``R209DegreeRepair.interior526,
      []),
    (``R209DegreeRepair.prescribed533,
      []),
    (``R209DegreeRepair.interior533,
      []),
    (``R209DegreeInputs.numbered472,
      [``R209DegreeInputs.program472]),
    (``R209DegreeRepair.triangle472_533,
      []),
    (``R209DegreeRepair.reducible472,
      [``R209DegreeInputs.valid472, ``R209DegreeRepair.source472,
       ``R209DegreeRepair.insertion472_533, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift]),
    (``R209DegreeInputs.numbered526,
      [``R209DegreeInputs.program526]),
    (``R209DegreeRepair.triangle526_533,
      []),
    (``R209DegreeRepair.reducible526,
      [``R209DegreeInputs.valid526, ``R209DegreeRepair.source526,
       ``R209DegreeRepair.insertion526_533, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift, ``KempeBoundaryReflection.transport_reverse])]
  let forbidden := [
    `sorryAx, `Lean.ofReduceBool,
    `FourColor.fourColorTheorem, `FourColor.CompositionalComplete,
    `FourColor.WheelComplete, `FourColor.SkeletonComplete,
    `FourColor.reducible_all, `FourColor.Bulk.Cfg471,
    `FourColor.Bulk.Hyb471, `FourColor.Bulk.Cfg525,
    `FourColor.Bulk.Hyb525, `FourColor.WheelRepairData,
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
    ``Bulk.Cfg532.reducible]
  unless repairs.length == expected.length && expected.all repairs.contains do
    throwError m!"Unexpected retained base repairs: {repairs}"
  logInfo m!"R209 degree family: {contracts.length} roots; \
    {all.toList.length} declarations; {repairs.length} original base repairs, standard axioms."
