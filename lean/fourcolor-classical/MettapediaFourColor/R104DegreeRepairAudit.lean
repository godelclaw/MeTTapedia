import MettapediaFourColor.R104DegreeRepair
import Lean.Util.CollectAxioms

/-!
# Audit of R104 prescribed-degree generator sharing

Native degree counts, interior vertices, triangles, full selected edges and
all 4 repairs are checked. Each lower independent original repair is
forbidden; only the 2 retained generator certificates may occur.
-/

open Lean Elab Command FourColor

run_cmd do
  let env ← getEnv
  let contracts : List (Name × List Name) := [
    (``R104DegreeRepair.prescribed155,
      []),
    (``R104DegreeRepair.interior155,
      []),
    (``R104DegreeRepair.prescribed156,
      []),
    (``R104DegreeRepair.interior156,
      []),
    (``R104DegreeRepair.prescribed248,
      []),
    (``R104DegreeRepair.interior248,
      []),
    (``R104DegreeRepair.prescribed265,
      []),
    (``R104DegreeRepair.interior265,
      []),
    (``R104DegreeRepair.prescribed435,
      []),
    (``R104DegreeRepair.interior435,
      []),
    (``R104DegreeRepair.prescribed471,
      []),
    (``R104DegreeRepair.interior471,
      []),
    (``R104DegreeInputs.numbered155,
      [``R104DegreeInputs.program155]),
    (``R104DegreeRepair.triangle155_471,
      []),
    (``R104DegreeRepair.reducible155,
      [``R104DegreeInputs.valid155, ``R104DegreeRepair.source155,
       ``R104DegreeRepair.insertion155_471, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift, ``KempeBoundaryReflection.transport_reverse]),
    (``R104DegreeInputs.numbered156,
      [``R104DegreeInputs.program156]),
    (``R104DegreeRepair.triangle156_265,
      []),
    (``R104DegreeRepair.reducible156,
      [``R104DegreeInputs.valid156, ``R104DegreeRepair.source156,
       ``R104DegreeRepair.insertion156_265, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift]),
    (``R104DegreeInputs.numbered248,
      [``R104DegreeInputs.program248]),
    (``R104DegreeRepair.triangle248_265,
      []),
    (``R104DegreeRepair.reducible248,
      [``R104DegreeInputs.valid248, ``R104DegreeRepair.source248,
       ``R104DegreeRepair.insertion248_265, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift]),
    (``R104DegreeInputs.numbered435,
      [``R104DegreeInputs.program435]),
    (``R104DegreeRepair.triangle435_471,
      []),
    (``R104DegreeRepair.reducible435,
      [``R104DegreeInputs.valid435, ``R104DegreeRepair.source435,
       ``R104DegreeRepair.insertion435_471, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift])]
  let forbidden := [
    `sorryAx, `Lean.ofReduceBool,
    `FourColor.fourColorTheorem, `FourColor.CompositionalComplete,
    `FourColor.WheelComplete, `FourColor.SkeletonComplete,
    `FourColor.reducible_all, `FourColor.Bulk.Cfg154,
    `FourColor.Bulk.Hyb154, `FourColor.Bulk.Cfg155,
    `FourColor.Bulk.Hyb155, `FourColor.Bulk.Cfg247,
    `FourColor.Bulk.Hyb247, `FourColor.Bulk.Cfg434,
    `FourColor.Bulk.Hyb434, `FourColor.WheelRepairData,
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
    ``Bulk.Cfg264.reducible,
    ``Bulk.Cfg470.reducible]
  unless repairs.length == expected.length && expected.all repairs.contains do
    throwError m!"Unexpected retained base repairs: {repairs}"
  logInfo m!"R104 degree family: {contracts.length} roots; \
    {all.toList.length} declarations; {repairs.length} original base repairs, standard axioms."
