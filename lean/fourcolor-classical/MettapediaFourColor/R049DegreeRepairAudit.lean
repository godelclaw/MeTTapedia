import MettapediaFourColor.R049DegreeRepair
import Lean.Util.CollectAxioms

/-!
# Audit of R049 prescribed-degree generator sharing

Native degree counts, interior vertices, triangles, full selected edges and
all five repairs are checked. Each lower independent original repair is
forbidden; only the three retained generator certificates may occur.
-/

open Lean Elab Command FourColor

run_cmd do
  let env ← getEnv
  let contracts : List (Name × List Name) := [
    (``R049DegreeRepair.prescribed049,
      []),
    (``R049DegreeRepair.interior049,
      []),
    (``R049DegreeRepair.prescribed050,
      []),
    (``R049DegreeRepair.interior050,
      []),
    (``R049DegreeRepair.prescribed125,
      []),
    (``R049DegreeRepair.interior125,
      []),
    (``R049DegreeRepair.prescribed137,
      []),
    (``R049DegreeRepair.interior137,
      []),
    (``R049DegreeRepair.prescribed338,
      []),
    (``R049DegreeRepair.interior338,
      []),
    (``R049DegreeRepair.prescribed359,
      []),
    (``R049DegreeRepair.interior359,
      []),
    (``R049DegreeRepair.prescribed403,
      []),
    (``R049DegreeRepair.interior403,
      []),
    (``R049DegreeRepair.prescribed412,
      []),
    (``R049DegreeRepair.interior412,
      []),
    (``R049DegreeInputs.numbered049,
      [``R049DegreeInputs.program049]),
    (``R049DegreeRepair.triangle049_137,
      []),
    (``R049DegreeRepair.reducible049,
      [``R049DegreeInputs.valid049, ``R049DegreeRepair.source049,
       ``R049DegreeRepair.insertion049_137, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift, ``KempeBoundaryReflection.transport_reverse]),
    (``R049DegreeInputs.numbered050,
      [``R049DegreeInputs.program050]),
    (``R049DegreeRepair.triangle050_137,
      []),
    (``R049DegreeRepair.reducible050,
      [``R049DegreeInputs.valid050, ``R049DegreeRepair.source050,
       ``R049DegreeRepair.insertion050_137, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift]),
    (``R049DegreeInputs.numbered125,
      [``R049DegreeInputs.program125]),
    (``R049DegreeRepair.triangle125_412,
      []),
    (``R049DegreeRepair.reducible125,
      [``R049DegreeInputs.valid125, ``R049DegreeRepair.source125,
       ``R049DegreeRepair.insertion125_412, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift, ``KempeBoundaryReflection.transport_reverse]),
    (``R049DegreeInputs.numbered338,
      [``R049DegreeInputs.program338]),
    (``R049DegreeRepair.triangle338_359,
      []),
    (``R049DegreeRepair.reducible338,
      [``R049DegreeInputs.valid338, ``R049DegreeRepair.source338,
       ``R049DegreeRepair.insertion338_359, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift]),
    (``R049DegreeInputs.numbered403,
      [``R049DegreeInputs.program403]),
    (``R049DegreeRepair.triangle403_412,
      []),
    (``R049DegreeRepair.reducible403,
      [``R049DegreeInputs.valid403, ``R049DegreeRepair.source403,
       ``R049DegreeRepair.insertion403_412, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift])]
  let forbidden := [
    `sorryAx, `Lean.ofReduceBool,
    `FourColor.fourColorTheorem, `FourColor.CompositionalComplete,
    `FourColor.WheelComplete, `FourColor.SkeletonComplete,
    `FourColor.reducible_all, `FourColor.Bulk.Cfg048,
    `FourColor.Bulk.Hyb048, `FourColor.Bulk.Cfg049,
    `FourColor.Bulk.Hyb049, `FourColor.Bulk.Cfg124,
    `FourColor.Bulk.Hyb124, `FourColor.Bulk.Cfg337,
    `FourColor.Bulk.Hyb337, `FourColor.Bulk.Cfg402,
    `FourColor.Bulk.Hyb402, `FourColor.WheelRepairData,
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
    ``Bulk.Cfg136.reducible,
    ``Bulk.Hyb358.reducible,
    ``Bulk.Hyb411.reducible]
  unless repairs.length == expected.length && expected.all repairs.contains do
    throwError m!"Unexpected retained base repairs: {repairs}"
  logInfo m!"R049 degree family: {contracts.length} roots; \
    {all.toList.length} declarations; {repairs.length} original base repairs, standard axioms."
