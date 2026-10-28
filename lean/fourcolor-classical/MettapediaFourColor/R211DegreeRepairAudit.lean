import MettapediaFourColor.R211DegreeRepair
import Lean.Util.CollectAxioms

/-!
# Audit of R211 prescribed-degree generator sharing

Native degree counts, interior vertices, triangles, full selected edges and
all 4 repairs are checked. Each lower independent original repair is
forbidden; only the 3 retained generator certificates may occur.
-/

open Lean Elab Command FourColor

run_cmd do
  let env ← getEnv
  let contracts : List (Name × List Name) := [
    (``R211DegreeRepair.prescribed211,
      []),
    (``R211DegreeRepair.interior211,
      []),
    (``R211DegreeRepair.prescribed272,
      []),
    (``R211DegreeRepair.interior272,
      []),
    (``R211DegreeRepair.prescribed273,
      []),
    (``R211DegreeRepair.interior273,
      []),
    (``R211DegreeRepair.prescribed295,
      []),
    (``R211DegreeRepair.interior295,
      []),
    (``R211DegreeRepair.prescribed299,
      []),
    (``R211DegreeRepair.interior299,
      []),
    (``R211DegreeRepair.prescribed480,
      []),
    (``R211DegreeRepair.interior480,
      []),
    (``R211DegreeRepair.prescribed511,
      []),
    (``R211DegreeRepair.interior511,
      []),
    (``R211DegreeInputs.numbered211,
      [``R211DegreeInputs.program211]),
    (``R211DegreeRepair.triangle211_299,
      []),
    (``R211DegreeRepair.reducible211,
      [``R211DegreeInputs.valid211, ``R211DegreeRepair.source211,
       ``R211DegreeRepair.insertion211_299, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift]),
    (``R211DegreeInputs.numbered272,
      [``R211DegreeInputs.program272]),
    (``R211DegreeRepair.triangle272_299,
      []),
    (``R211DegreeRepair.reducible272,
      [``R211DegreeInputs.valid272, ``R211DegreeRepair.source272,
       ``R211DegreeRepair.insertion272_299, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift]),
    (``R211DegreeInputs.numbered273,
      [``R211DegreeInputs.program273]),
    (``R211DegreeRepair.triangle273_295,
      []),
    (``R211DegreeRepair.reducible273,
      [``R211DegreeInputs.valid273, ``R211DegreeRepair.source273,
       ``R211DegreeRepair.insertion273_295, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift]),
    (``R211DegreeInputs.numbered480,
      [``R211DegreeInputs.program480]),
    (``R211DegreeRepair.triangle480_511,
      []),
    (``R211DegreeRepair.reducible480,
      [``R211DegreeInputs.valid480, ``R211DegreeRepair.source480,
       ``R211DegreeRepair.insertion480_511, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift])]
  let forbidden := [
    `sorryAx, `Lean.ofReduceBool,
    `FourColor.fourColorTheorem, `FourColor.CompositionalComplete,
    `FourColor.WheelComplete, `FourColor.SkeletonComplete,
    `FourColor.reducible_all, `FourColor.Bulk.Cfg210,
    `FourColor.Bulk.Hyb210, `FourColor.Bulk.Cfg271,
    `FourColor.Bulk.Hyb271, `FourColor.Bulk.Cfg272,
    `FourColor.Bulk.Hyb272, `FourColor.Bulk.Cfg479,
    `FourColor.Bulk.Hyb479, `FourColor.WheelRepairData,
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
    ``Bulk.Cfg294.reducible,
    ``Bulk.Cfg298.reducible,
    ``Bulk.Cfg510.reducible]
  unless repairs.length == expected.length && expected.all repairs.contains do
    throwError m!"Unexpected retained base repairs: {repairs}"
  logInfo m!"R211 degree family: {contracts.length} roots; \
    {all.toList.length} declarations; {repairs.length} original base repairs, standard axioms."
