import MettapediaFourColor.SkeletonFifthRepair
import Lean.Util.CollectAxioms

/-!
# Audit of fifth-skeleton boundary-triangle repairs

The 5 native descents retain complete fields, selected edges
and ordered rings. Only the 3 retained original bases may occur.
-/

open Lean Elab Command FourColor

run_cmd do
  let env ← getEnv
  let contracts : List (Name × List Name) := [
    (``SkeletonFifthInputs.numbered086,
      [``SkeletonFifthInputs.program086]),
    (``SkeletonFifthRepair.triangle086_201,
      []),
    (``SkeletonFifthRepair.reducible086,
      [``SkeletonFifthInputs.valid086, ``SkeletonFifthRepair.source086,
       ``SkeletonFifthRepair.insertion086_201, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift]),
    (``SkeletonFifthInputs.numbered154,
      [``SkeletonFifthInputs.program154]),
    (``SkeletonFifthRepair.triangle154_201,
      []),
    (``SkeletonFifthRepair.reducible154,
      [``SkeletonFifthInputs.valid154, ``SkeletonFifthRepair.source154,
       ``SkeletonFifthRepair.insertion154_201, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift]),
    (``SkeletonFifthInputs.numbered157,
      [``SkeletonFifthInputs.program157]),
    (``SkeletonFifthRepair.triangle157_197,
      []),
    (``SkeletonFifthRepair.reducible157,
      [``SkeletonFifthInputs.valid157, ``SkeletonFifthRepair.source157,
       ``SkeletonFifthRepair.insertion157_197, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift]),
    (``SkeletonFifthInputs.numbered158,
      [``SkeletonFifthInputs.program158]),
    (``SkeletonFifthRepair.triangle158_266,
      []),
    (``SkeletonFifthRepair.reducible158,
      [``SkeletonFifthInputs.valid158, ``SkeletonFifthRepair.source158,
       ``SkeletonFifthRepair.insertion158_266, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift]),
    (``SkeletonFifthInputs.numbered247,
      [``SkeletonFifthInputs.program247]),
    (``SkeletonFifthRepair.triangle247_266,
      []),
    (``SkeletonFifthRepair.reducible247,
      [``SkeletonFifthInputs.valid247, ``SkeletonFifthRepair.source247,
       ``SkeletonFifthRepair.insertion247_266, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift])]
  let forbidden := [
    `sorryAx, `Lean.ofReduceBool,
    `FourColor.fourColorTheorem, `FourColor.CompositionalComplete,
    `FourColor.WheelComplete, `FourColor.SkeletonComplete,
    `FourColor.reducible_all, `FourColor.Bulk.Cfg085,
    `FourColor.Bulk.Hyb085, `FourColor.Bulk.Cfg153,
    `FourColor.Bulk.Hyb153, `FourColor.Bulk.Cfg156,
    `FourColor.Bulk.Hyb156, `FourColor.Bulk.Cfg157,
    `FourColor.Bulk.Hyb157, `FourColor.Bulk.Cfg246,
    `FourColor.Bulk.Hyb246, `FourColor.WheelRepairData,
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
    ``Bulk.Hyb196.reducible,
    ``Bulk.Cfg200.reducible,
    ``Bulk.Cfg265.reducible]
  unless repairs.length == expected.length && expected.all repairs.contains do
    throwError m!"Unexpected retained base repairs: {repairs}"
  logInfo m!"Fifth skeleton descent: {contracts.length} roots; \
    {all.toList.length} declarations; {repairs.length} original base repairs, standard axioms."
