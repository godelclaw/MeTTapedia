import MettapediaFourColor.R101DegreeRepair
import Lean.Util.CollectAxioms

/-!
# Audit of R101 prescribed-degree generator sharing

Native degree counts, interior vertices, triangles, full selected edges and
all six repairs are checked. The derived R377 contract is required by R362;
its old independent repair is forbidden. The rejected R360 inheritance is
kept as an exact decoder and complete-assignment obstruction.
-/

open Lean Elab Command FourColor

run_cmd do
  let env ← getEnv
  let contracts : List (Name × List Name) := [
    (``R101DegreeRepair.prescribed101,
      []),
    (``R101DegreeRepair.interior101,
      []),
    (``R101DegreeRepair.prescribed360,
      []),
    (``R101DegreeRepair.interior360,
      []),
    (``R101DegreeRepair.prescribed362,
      []),
    (``R101DegreeRepair.interior362,
      []),
    (``R101DegreeRepair.prescribed377,
      []),
    (``R101DegreeRepair.interior377,
      []),
    (``R101DegreeRepair.prescribed394,
      []),
    (``R101DegreeRepair.interior394,
      []),
    (``R101DegreeRepair.prescribed413,
      []),
    (``R101DegreeRepair.interior413,
      []),
    (``R101DegreeRepair.prescribed420,
      []),
    (``R101DegreeRepair.interior420,
      []),
    (``R101DegreeRepair.prescribed447,
      []),
    (``R101DegreeRepair.interior447,
      []),
    (``R101DegreeRepair.prescribed556,
      []),
    (``R101DegreeRepair.interior556,
      []),
    (``R101DegreeRepair.prescribed558,
      []),
    (``R101DegreeRepair.interior558,
      []),
    (``R101DegreeInputs.numbered101,
      [``R101DegreeInputs.program101]),
    (``R101DegreeRepair.triangle101_394,
      []),
    (``R101DegreeRepair.reducible101,
      [``R101DegreeInputs.valid101, ``R101DegreeRepair.source101,
       ``R101DegreeRepair.insertion101_394, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift]),
    (``R101DegreeInputs.numbered362,
      [``R101DegreeInputs.program362]),
    (``R101DegreeRepair.triangle362_377,
      []),
    (``R101DegreeRepair.reducible362,
      [``R101DegreeInputs.valid362, ``R101DegreeRepair.source362,
       ``R101DegreeRepair.insertion362_377, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift, ``R101DegreeRepair.repair377,
       ``R101DegreeRepair.descend377_394, ``R101DegreeRepair.marked377]),
    (``R101DegreeInputs.numbered377,
      [``R101DegreeInputs.program377]),
    (``R101DegreeRepair.triangle377_394,
      []),
    (``R101DegreeRepair.reducible377,
      [``R101DegreeInputs.valid377, ``R101DegreeRepair.source377,
       ``R101DegreeRepair.insertion377_394, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift]),
    (``R101DegreeInputs.numbered413,
      [``R101DegreeInputs.program413]),
    (``R101DegreeRepair.triangle413_558,
      []),
    (``R101DegreeRepair.reducible413,
      [``R101DegreeInputs.valid413, ``R101DegreeRepair.source413,
       ``R101DegreeRepair.insertion413_558, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift, ``KempeBoundaryReflection.transport_reverse]),
    (``R101DegreeInputs.numbered420,
      [``R101DegreeInputs.program420]),
    (``R101DegreeRepair.triangle420_447,
      []),
    (``R101DegreeRepair.reducible420,
      [``R101DegreeInputs.valid420, ``R101DegreeRepair.source420,
       ``R101DegreeRepair.insertion420_447, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift]),
    (``R101DegreeInputs.numbered556,
      [``R101DegreeInputs.program556]),
    (``R101DegreeRepair.triangle556_558,
      []),
    (``R101DegreeRepair.reducible556,
      [``R101DegreeInputs.valid556, ``R101DegreeRepair.source556,
       ``R101DegreeRepair.insertion556_558, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift]),
    (``R101DegreeRepair.rejectedDecoder360,
      []),
    (``R101DegreeRepair.rejectedSource360,
      []),
    (``R101DegreeRepair.rejectedNativeSource360,
      [``R101DegreeRepair.source360, ``R101DegreeRepair.marks360,
       ``R101DegreeRepair.rejectedSource360])]
  let forbidden := [
    `sorryAx, `Lean.ofReduceBool,
    `FourColor.fourColorTheorem, `FourColor.CompositionalComplete,
    `FourColor.WheelComplete, `FourColor.SkeletonComplete,
    `FourColor.reducible_all, `FourColor.Bulk.Cfg100,
    `FourColor.Bulk.Hyb100, `FourColor.Bulk.Cfg361,
    `FourColor.Bulk.Hyb361, `FourColor.Bulk.Cfg376,
    `FourColor.Bulk.Hyb376, `FourColor.Bulk.Cfg412,
    `FourColor.Bulk.Hyb412, `FourColor.Bulk.Cfg419,
    `FourColor.Bulk.Hyb419, `FourColor.Bulk.Cfg555,
    `FourColor.Bulk.Hyb555, `FourColor.WheelRepairData,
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
    ``Bulk.Hyb393.reducible,
    ``Bulk.Cfg446.reducible,
    ``Bulk.Cfg557.reducible]
  unless repairs.length == expected.length && expected.all repairs.contains do
    throwError m!"Unexpected retained base repairs: {repairs}"
  logInfo m!"R101 degree family: {contracts.length} roots; \
    {all.toList.length} declarations; {repairs.length} original base repairs, standard axioms."
