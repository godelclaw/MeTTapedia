import MettapediaFourColor.JointTriangleRepair
import Lean.Util.CollectAxioms

/-!
# Audit of joint two-triangle contraction descent

The actual lower native contract and both field transports are required.
Only the retained R219 repair may appear among original certificates.
-/

open Lean Elab Command FourColor

run_cmd do
  let env ← getEnv
  let contracts : List (Name × List Name) := [
    (``JointTriangleInputs.numbered151, [``JointTriangleInputs.program151]),
    (``JointTriangleRepair.nativeTriangle, []),
    (``JointTriangleRepair.reducible151,
      [``JointTriangleInputs.valid151, ``JointTriangleRepair.source151,
       ``JointTriangleRepair.middleRepair, ``JointTriangleRepair.middlePorts,
       ``JointTriangleRepair.firstInsertion, ``JointTriangleRepair.secondInsertion,
       ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift])]
  let forbidden := [
    `sorryAx, `Lean.ofReduceBool, `FourColor.fourColorTheorem,
    `FourColor.CompositionalComplete, `FourColor.WheelComplete,
    `FourColor.SkeletonComplete, `FourColor.reducible_all,
    `FourColor.Bulk.Cfg150, `FourColor.Bulk.Hyb150,
    `FourColor.Bulk.Cfg190, `FourColor.Bulk.Hyb190,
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
  let expected := [``Bulk.Hyb218.reducible]
  unless repairs.length == expected.length && expected.all repairs.contains do
    throwError m!"Unexpected retained base repairs: {repairs}"
  logInfo m!"Joint two-triangle descent: {contracts.length} roots; \
    {all.toList.length} declarations; {repairs.length} original base repairs, standard axioms."
