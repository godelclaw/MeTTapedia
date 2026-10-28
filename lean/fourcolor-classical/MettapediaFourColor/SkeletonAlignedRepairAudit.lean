import MettapediaFourColor.SkeletonAlignedRepair
import Lean.Util.CollectAxioms

/-!
# Audit of native repair through an alternative core alignment

Only the retained original R261 certificate may occur. The lower native
contract is unchanged; its complete witness follows the checked permutation.
-/

theorem FourColor.AlignedReferenceContract :
    FourColor.SkeletonAlignedInputs.selected246 = FourColor.cf246 := rfl

open Lean Elab Command FourColor

run_cmd do
  let env ← getEnv
  let contracts : List (Name × List Name) := [
    (``SkeletonAlignedInputs.numbered246, [``SkeletonAlignedInputs.program246]),
    (``SkeletonAlignedInputs.numbered261, [``SkeletonAlignedInputs.program261]),
    (``FourColor.AlignedReferenceContract, []),
    (``SkeletonAlignedRepair.nativeTriangle, []),
    (``SkeletonAlignedRepair.reducible246,
      [``SkeletonAlignedInputs.valid246, ``SkeletonAlignedRepair.source246,
       ``SkeletonAlignedRepair.relabel, ``SkeletonAlignedRepair.insertion,
       ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift])]
  let forbidden := [
    `sorryAx, `Lean.ofReduceBool, `FourColor.fourColorTheorem,
    `FourColor.CompositionalComplete, `FourColor.WheelComplete,
    `FourColor.SkeletonComplete, `FourColor.reducible_all,
    `FourColor.Bulk.Cfg245, `FourColor.Bulk.Hyb245,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData]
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
  let expected := [``Bulk.Cfg260.reducible]
  unless repairs.length == expected.length && expected.all repairs.contains do
    throwError m!"Unexpected retained base repairs: {repairs}"
  logInfo m!"Aligned native descent: {contracts.length} roots; \
    {all.toList.length} declarations; {repairs.length} original base repairs, standard axioms."
