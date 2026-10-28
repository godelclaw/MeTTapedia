import MettapediaFourColor.R017DegreeRepair
import Lean.Util.CollectAxioms

/-!
# Audit of R017 prescribed-degree generator sharing

Native degree counts, interior vertices, triangles, full selected edges and
all nine repairs are checked. The derived R119 contract is required by R113;
its old independent repair is forbidden. The rejected R055 inheritance is
kept as an exact decoder and complete-assignment obstruction.
-/

open Lean Elab Command FourColor

run_cmd do
  let env ← getEnv
  let contracts : List (Name × List Name) := [
    (``R017DegreeRepair.prescribed017,
      []),
    (``R017DegreeRepair.interior017,
      []),
    (``R017DegreeRepair.prescribed053,
      []),
    (``R017DegreeRepair.interior053,
      []),
    (``R017DegreeRepair.prescribed055,
      []),
    (``R017DegreeRepair.interior055,
      []),
    (``R017DegreeRepair.prescribed056,
      []),
    (``R017DegreeRepair.interior056,
      []),
    (``R017DegreeRepair.prescribed061,
      []),
    (``R017DegreeRepair.interior061,
      []),
    (``R017DegreeRepair.prescribed074,
      []),
    (``R017DegreeRepair.interior074,
      []),
    (``R017DegreeRepair.prescribed113,
      []),
    (``R017DegreeRepair.interior113,
      []),
    (``R017DegreeRepair.prescribed118,
      []),
    (``R017DegreeRepair.interior118,
      []),
    (``R017DegreeRepair.prescribed119,
      []),
    (``R017DegreeRepair.interior119,
      []),
    (``R017DegreeRepair.prescribed120,
      []),
    (``R017DegreeRepair.interior120,
      []),
    (``R017DegreeRepair.prescribed124,
      []),
    (``R017DegreeRepair.interior124,
      []),
    (``R017DegreeRepair.prescribed138,
      []),
    (``R017DegreeRepair.interior138,
      []),
    (``R017DegreeRepair.prescribed140,
      []),
    (``R017DegreeRepair.interior140,
      []),
    (``R017DegreeRepair.prescribed141,
      []),
    (``R017DegreeRepair.interior141,
      []),
    (``R017DegreeInputs.numbered017,
      [``R017DegreeInputs.program017]),
    (``R017DegreeRepair.triangle017_074,
      []),
    (``R017DegreeRepair.reducible017,
      [``R017DegreeInputs.valid017, ``R017DegreeRepair.source017,
       ``R017DegreeRepair.insertion017_074, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift]),
    (``R017DegreeInputs.numbered053,
      [``R017DegreeInputs.program053]),
    (``R017DegreeRepair.triangle053_074,
      []),
    (``R017DegreeRepair.reducible053,
      [``R017DegreeInputs.valid053, ``R017DegreeRepair.source053,
       ``R017DegreeRepair.insertion053_074, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift]),
    (``R017DegreeInputs.numbered056,
      [``R017DegreeInputs.program056]),
    (``R017DegreeRepair.triangle056_074,
      []),
    (``R017DegreeRepair.reducible056,
      [``R017DegreeInputs.valid056, ``R017DegreeRepair.source056,
       ``R017DegreeRepair.insertion056_074, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift]),
    (``R017DegreeInputs.numbered061,
      [``R017DegreeInputs.program061]),
    (``R017DegreeRepair.triangle061_140,
      []),
    (``R017DegreeRepair.reducible061,
      [``R017DegreeInputs.valid061, ``R017DegreeRepair.source061,
       ``R017DegreeRepair.insertion061_140, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift]),
    (``R017DegreeInputs.numbered113,
      [``R017DegreeInputs.program113]),
    (``R017DegreeRepair.triangle113_119,
      []),
    (``R017DegreeRepair.reducible113,
      [``R017DegreeInputs.valid113, ``R017DegreeRepair.source113,
       ``R017DegreeRepair.insertion113_119, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift, ``R017DegreeRepair.repair119,
       ``R017DegreeRepair.descend119_141, ``R017DegreeRepair.marked119]),
    (``R017DegreeInputs.numbered118,
      [``R017DegreeInputs.program118]),
    (``R017DegreeRepair.triangle118_140,
      []),
    (``R017DegreeRepair.reducible118,
      [``R017DegreeInputs.valid118, ``R017DegreeRepair.source118,
       ``R017DegreeRepair.insertion118_140, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift]),
    (``R017DegreeInputs.numbered119,
      [``R017DegreeInputs.program119]),
    (``R017DegreeRepair.triangle119_141,
      []),
    (``R017DegreeRepair.reducible119,
      [``R017DegreeInputs.valid119, ``R017DegreeRepair.source119,
       ``R017DegreeRepair.insertion119_141, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift]),
    (``R017DegreeInputs.numbered120,
      [``R017DegreeInputs.program120]),
    (``R017DegreeRepair.triangle120_138,
      []),
    (``R017DegreeRepair.reducible120,
      [``R017DegreeInputs.valid120, ``R017DegreeRepair.source120,
       ``R017DegreeRepair.insertion120_138, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift]),
    (``R017DegreeInputs.numbered124,
      [``R017DegreeInputs.program124]),
    (``R017DegreeRepair.triangle124_140,
      []),
    (``R017DegreeRepair.reducible124,
      [``R017DegreeInputs.valid124, ``R017DegreeRepair.source124,
       ``R017DegreeRepair.insertion124_140, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift]),
    (``R017DegreeRepair.rejectedDecoder055,
      []),
    (``R017DegreeRepair.rejectedSource055,
      []),
    (``R017DegreeRepair.rejectedNativeSource055,
      [``R017DegreeRepair.source055, ``R017DegreeRepair.marks055,
       ``R017DegreeRepair.rejectedSource055])]
  let forbidden := [
    `sorryAx, `Lean.ofReduceBool,
    `FourColor.fourColorTheorem, `FourColor.CompositionalComplete,
    `FourColor.WheelComplete, `FourColor.SkeletonComplete,
    `FourColor.reducible_all, `FourColor.Bulk.Cfg016,
    `FourColor.Bulk.Hyb016, `FourColor.Bulk.Cfg052,
    `FourColor.Bulk.Hyb052, `FourColor.Bulk.Cfg055,
    `FourColor.Bulk.Hyb055, `FourColor.Bulk.Cfg060,
    `FourColor.Bulk.Hyb060, `FourColor.Bulk.Cfg112,
    `FourColor.Bulk.Hyb112, `FourColor.Bulk.Cfg117,
    `FourColor.Bulk.Hyb117, `FourColor.Bulk.Cfg118,
    `FourColor.Bulk.Hyb118, `FourColor.Bulk.Cfg119,
    `FourColor.Bulk.Hyb119, `FourColor.Bulk.Cfg123,
    `FourColor.Bulk.Hyb123, `FourColor.WheelRepairData,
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
    ``Bulk.Hyb073.reducible,
    ``Bulk.Cfg137.reducible,
    ``Bulk.Cfg139.reducible,
    ``Bulk.Hyb140.reducible]
  unless repairs.length == expected.length && expected.all repairs.contains do
    throwError m!"Unexpected retained base repairs: {repairs}"
  logInfo m!"R017 degree family: {contracts.length} roots; \
    {all.toList.length} declarations; {repairs.length} original base repairs, standard axioms."
