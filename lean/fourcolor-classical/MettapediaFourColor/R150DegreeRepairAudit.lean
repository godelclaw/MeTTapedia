import MettapediaFourColor.R150DegreeRepair
import Lean.Util.CollectAxioms

/-!
# Audit of R150 prescribed-degree generator sharing

Native degree counts, interior vertices, triangles, full selected edges and
all 2 repairs are checked. Each lower independent original repair is
forbidden; only the 2 retained generator certificates may occur.
-/

open Lean Elab Command FourColor

run_cmd do
  let env ← getEnv
  let contracts : List (Name × List Name) := [
    (``R150DegreeRepair.prescribed589,
      []),
    (``R150DegreeRepair.interior589,
      []),
    (``R150DegreeRepair.prescribed599,
      []),
    (``R150DegreeRepair.interior599,
      []),
    (``R150DegreeRepair.prescribed604,
      []),
    (``R150DegreeRepair.interior604,
      []),
    (``R150DegreeRepair.prescribed613,
      []),
    (``R150DegreeRepair.interior613,
      []),
    (``R150DegreeInputs.numbered589,
      [``R150DegreeInputs.program589]),
    (``R150DegreeRepair.triangle589_613,
      []),
    (``R150DegreeRepair.reducible589,
      [``R150DegreeInputs.valid589, ``R150DegreeRepair.source589,
       ``R150DegreeRepair.insertion589_613, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift]),
    (``R150DegreeInputs.numbered599,
      [``R150DegreeInputs.program599]),
    (``R150DegreeRepair.triangle599_604,
      []),
    (``R150DegreeRepair.reducible599,
      [``R150DegreeInputs.valid599, ``R150DegreeRepair.source599,
       ``R150DegreeRepair.insertion599_604, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift])]
  let forbidden := [
    `sorryAx, `Lean.ofReduceBool,
    `FourColor.fourColorTheorem, `FourColor.CompositionalComplete,
    `FourColor.WheelComplete, `FourColor.SkeletonComplete,
    `FourColor.reducible_all, `FourColor.Bulk.Cfg588,
    `FourColor.Bulk.Hyb588, `FourColor.Bulk.Cfg598,
    `FourColor.Bulk.Hyb598, `FourColor.WheelRepairData,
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
    ``Bulk.Cfg603.reducible,
    ``Bulk.Hyb612.reducible]
  unless repairs.length == expected.length && expected.all repairs.contains do
    throwError m!"Unexpected retained base repairs: {repairs}"
  logInfo m!"R150 degree family: {contracts.length} roots; \
    {all.toList.length} declarations; {repairs.length} original base repairs, standard axioms."
