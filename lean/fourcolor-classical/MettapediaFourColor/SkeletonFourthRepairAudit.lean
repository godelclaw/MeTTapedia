import MettapediaFourColor.SkeletonFourthRepair
import Lean.Util.CollectAxioms

/-!
# Audit of fourth-skeleton boundary-triangle repairs

The 6 native descents retain complete fields, selected edges
and ordered rings. Only the 4 retained original bases may occur.
-/

open Lean Elab Command FourColor

run_cmd do
  let env ← getEnv
  let contracts : List (Name × List Name) := [
    (``SkeletonFourthInputs.numbered153,
      [``SkeletonFourthInputs.program153]),
    (``SkeletonFourthRepair.triangle153_260,
      []),
    (``SkeletonFourthRepair.reducible153,
      [``SkeletonFourthInputs.valid153, ``SkeletonFourthRepair.source153,
       ``SkeletonFourthRepair.insertion153_260, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift]),
    (``SkeletonFourthInputs.numbered178,
      [``SkeletonFourthInputs.program178]),
    (``SkeletonFourthRepair.triangle178_281,
      []),
    (``SkeletonFourthRepair.reducible178,
      [``SkeletonFourthInputs.valid178, ``SkeletonFourthRepair.source178,
       ``SkeletonFourthRepair.insertion178_281, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift]),
    (``SkeletonFourthInputs.numbered245,
      [``SkeletonFourthInputs.program245]),
    (``SkeletonFourthRepair.triangle245_260,
      []),
    (``SkeletonFourthRepair.reducible245,
      [``SkeletonFourthInputs.valid245, ``SkeletonFourthRepair.source245,
       ``SkeletonFourthRepair.insertion245_260, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift]),
    (``SkeletonFourthInputs.numbered252,
      [``SkeletonFourthInputs.program252]),
    (``SkeletonFourthRepair.triangle252_281,
      []),
    (``SkeletonFourthRepair.reducible252,
      [``SkeletonFourthInputs.valid252, ``SkeletonFourthRepair.source252,
       ``SkeletonFourthRepair.insertion252_281, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift]),
    (``SkeletonFourthInputs.numbered432,
      [``SkeletonFourthInputs.program432]),
    (``SkeletonFourthRepair.triangle432_467,
      []),
    (``SkeletonFourthRepair.reducible432,
      [``SkeletonFourthInputs.valid432, ``SkeletonFourthRepair.source432,
       ``SkeletonFourthRepair.insertion432_467, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift]),
    (``SkeletonFourthInputs.numbered434,
      [``SkeletonFourthInputs.program434]),
    (``SkeletonFourthRepair.triangle434_469,
      []),
    (``SkeletonFourthRepair.reducible434,
      [``SkeletonFourthInputs.valid434, ``SkeletonFourthRepair.source434,
       ``SkeletonFourthRepair.insertion434_469, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift])]
  let forbidden := [
    `sorryAx, `Lean.ofReduceBool,
    `FourColor.fourColorTheorem, `FourColor.CompositionalComplete,
    `FourColor.WheelComplete, `FourColor.SkeletonComplete,
    `FourColor.reducible_all, `FourColor.Bulk.Cfg152,
    `FourColor.Bulk.Hyb152, `FourColor.Bulk.Cfg177,
    `FourColor.Bulk.Hyb177, `FourColor.Bulk.Cfg244,
    `FourColor.Bulk.Hyb244, `FourColor.Bulk.Cfg251,
    `FourColor.Bulk.Hyb251, `FourColor.Bulk.Cfg431,
    `FourColor.Bulk.Hyb431, `FourColor.Bulk.Cfg433,
    `FourColor.Bulk.Hyb433, `FourColor.WheelRepairData,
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
    ``Bulk.Hyb259.reducible,
    ``Bulk.Hyb280.reducible,
    ``Bulk.Cfg466.reducible,
    ``Bulk.Cfg468.reducible]
  unless repairs.length == expected.length && expected.all repairs.contains do
    throwError m!"Unexpected retained base repairs: {repairs}"
  logInfo m!"Fourth skeleton descent: {contracts.length} roots; \
    {all.toList.length} declarations; {repairs.length} original base repairs, standard axioms."
