import MettapediaFourColor.R078DegreeRepair
import Lean.Util.CollectAxioms

/-!
# Audit of R078 prescribed-degree generator sharing

Native degree counts, interior vertices, triangles, full selected edges and
all 4 repairs are checked. Each lower independent original repair is
forbidden; only the 3 retained generator certificates may occur.
-/

open Lean Elab Command FourColor

run_cmd do
  let env ← getEnv
  let contracts : List (Name × List Name) := [
    (``R078DegreeRepair.prescribed344,
      []),
    (``R078DegreeRepair.interior344,
      []),
    (``R078DegreeRepair.prescribed363,
      []),
    (``R078DegreeRepair.interior363,
      []),
    (``R078DegreeRepair.prescribed368,
      []),
    (``R078DegreeRepair.interior368,
      []),
    (``R078DegreeRepair.prescribed424,
      []),
    (``R078DegreeRepair.interior424,
      []),
    (``R078DegreeRepair.prescribed425,
      []),
    (``R078DegreeRepair.interior425,
      []),
    (``R078DegreeRepair.prescribed451,
      []),
    (``R078DegreeRepair.interior451,
      []),
    (``R078DegreeRepair.prescribed453,
      []),
    (``R078DegreeRepair.interior453,
      []),
    (``R078DegreeInputs.numbered344,
      [``R078DegreeInputs.program344]),
    (``R078DegreeRepair.triangle344_368,
      []),
    (``R078DegreeRepair.reducible344,
      [``R078DegreeInputs.valid344, ``R078DegreeRepair.source344,
       ``R078DegreeRepair.insertion344_368, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift]),
    (``R078DegreeInputs.numbered363,
      [``R078DegreeInputs.program363]),
    (``R078DegreeRepair.triangle363_451,
      []),
    (``R078DegreeRepair.reducible363,
      [``R078DegreeInputs.valid363, ``R078DegreeRepair.source363,
       ``R078DegreeRepair.insertion363_451, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift, ``KempeBoundaryReflection.transport_reverse]),
    (``R078DegreeInputs.numbered424,
      [``R078DegreeInputs.program424]),
    (``R078DegreeRepair.triangle424_453,
      []),
    (``R078DegreeRepair.reducible424,
      [``R078DegreeInputs.valid424, ``R078DegreeRepair.source424,
       ``R078DegreeRepair.insertion424_453, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift]),
    (``R078DegreeInputs.numbered425,
      [``R078DegreeInputs.program425]),
    (``R078DegreeRepair.triangle425_453,
      []),
    (``R078DegreeRepair.reducible425,
      [``R078DegreeInputs.valid425, ``R078DegreeRepair.source425,
       ``R078DegreeRepair.insertion425_453, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift]),
    (``R078DegreeRepair.central344, []),
    (``R078DegreeRepair.central363, []),
    (``R078DegreeRepair.central368, []),
    (``R078DegreeRepair.central424, []),
    (``R078DegreeRepair.central425, []),
    (``R078DegreeRepair.central451, []),
    (``R078DegreeRepair.central453, [])]
  let forbidden := [
    `sorryAx, `Lean.ofReduceBool,
    `FourColor.fourColorTheorem, `FourColor.CompositionalComplete,
    `FourColor.WheelComplete, `FourColor.SkeletonComplete,
    `FourColor.reducible_all, `FourColor.Bulk.Cfg343,
    `FourColor.Bulk.Hyb343, `FourColor.Bulk.Cfg362,
    `FourColor.Bulk.Hyb362, `FourColor.Bulk.Cfg423,
    `FourColor.Bulk.Hyb423, `FourColor.Bulk.Cfg424,
    `FourColor.Bulk.Hyb424, `FourColor.WheelRepairData,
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
    ``Bulk.Cfg367.reducible,
    ``Bulk.Cfg450.reducible,
    ``Bulk.Cfg452.reducible]
  unless repairs.length == expected.length && expected.all repairs.contains do
    throwError m!"Unexpected retained base repairs: {repairs}"
  logInfo m!"R078 degree family: {contracts.length} roots; \
    {all.toList.length} declarations; {repairs.length} original base repairs, standard axioms."
