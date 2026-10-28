import MettapediaFourColor.R184DegreeRepair
import Lean.Util.CollectAxioms

/-!
# Audit of R184 prescribed-degree generator sharing

Native degree counts, interior vertices, triangles, full selected edges and
all 2 repairs are checked. Each lower independent original repair is
forbidden; only the 2 retained generator certificates may occur.
-/

open Lean Elab Command FourColor

run_cmd do
  let env ← getEnv
  let contracts : List (Name × List Name) := [
    (``R184DegreeRepair.prescribed243,
      []),
    (``R184DegreeRepair.interior243,
      []),
    (``R184DegreeRepair.prescribed253,
      []),
    (``R184DegreeRepair.interior253,
      []),
    (``R184DegreeRepair.prescribed422,
      []),
    (``R184DegreeRepair.interior422,
      []),
    (``R184DegreeRepair.prescribed449,
      []),
    (``R184DegreeRepair.interior449,
      []),
    (``R184DegreeInputs.numbered243,
      [``R184DegreeInputs.program243]),
    (``R184DegreeRepair.triangle243_253,
      []),
    (``R184DegreeRepair.reducible243,
      [``R184DegreeInputs.valid243, ``R184DegreeRepair.source243,
       ``R184DegreeRepair.insertion243_253, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift]),
    (``R184DegreeInputs.numbered422,
      [``R184DegreeInputs.program422]),
    (``R184DegreeRepair.triangle422_449,
      []),
    (``R184DegreeRepair.reducible422,
      [``R184DegreeInputs.valid422, ``R184DegreeRepair.source422,
       ``R184DegreeRepair.insertion422_449, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift, ``KempeBoundaryReflection.transport_reverse])]
  let forbidden := [
    `sorryAx, `Lean.ofReduceBool,
    `FourColor.fourColorTheorem, `FourColor.CompositionalComplete,
    `FourColor.WheelComplete, `FourColor.SkeletonComplete,
    `FourColor.reducible_all, `FourColor.Bulk.Cfg242,
    `FourColor.Bulk.Hyb242, `FourColor.Bulk.Cfg421,
    `FourColor.Bulk.Hyb421, `FourColor.WheelRepairData,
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
    ``Bulk.Hyb252.reducible,
    ``Bulk.Hyb448.reducible]
  unless repairs.length == expected.length && expected.all repairs.contains do
    throwError m!"Unexpected retained base repairs: {repairs}"
  logInfo m!"R184 degree family: {contracts.length} roots; \
    {all.toList.length} declarations; {repairs.length} original base repairs, standard axioms."
