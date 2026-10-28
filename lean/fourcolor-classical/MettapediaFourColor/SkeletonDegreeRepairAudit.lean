import MettapediaFourColor.SkeletonDegreeRepair
import Lean.Util.CollectAxioms

open Lean Elab Command FourColor

run_cmd do
  let env ← getEnv
  let contracts : List (Name × List Name) := [
    (``BoundaryTriangleContractRepair.source_lift, [``BoundaryTriangleContractRepair.extend]),
    (``BoundaryTriangleContractRepair.descent,
      [``BoundaryTriangleContractRepair.source_lift, ``BoundaryTriangleRepair.reconstruct,
        ``KempeBoundarySplit.coclosure_collapse]),
    (``BoundaryTriangleContractRepair.transport, [``KempeBoundarySplit.graph_rotate_back]),
    (``ConfigurationContractRepair.assignmentEquiv, []),
    (``SkeletonDegreeInputs.numbered080, [``SkeletonDegreeInputs.program080]),
    (``SkeletonDegreeInputs.numbered095, [``SkeletonDegreeInputs.program095]),
    (``SkeletonDegreeRepair.insertion, []),
    (``SkeletonDegreeRepair.triangle080, []),
    (``SkeletonDegreeRepair.marks_insertion, []),
    (``SkeletonDegreeRepair.repair080,
      [``BoundaryTriangleContractRepair.descent, ``SkeletonDegreeRepair.insertion,
        ``SkeletonDegreeRepair.marks_insertion, ``SkeletonDegreeRepair.repair095]),
    (``SkeletonDegreeRepair.reducible080,
      [``SkeletonDegreeRepair.valid080, ``SkeletonDegreeRepair.source080,
        ``SkeletonDegreeRepair.repair080, ``Bulk.Hyb094.reducible])]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.fourColorTheorem,
    `FourColor.CompositionalComplete, `FourColor.WheelComplete, `FourColor.reducible_all,
    `FourColor.Bulk.Cfg079, `FourColor.Bulk.Hyb079,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut all : NameSet := {}
  for (root,required) in contracts do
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
        throwError m!"Missing joint contraction-descent argument in {root}: {name}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  let repairs := all.toList.filter fun name => match name with
    | .str stem "reducible" => stem.toString.startsWith "FourColor.Bulk.Cfg" ||
        stem.toString.startsWith "FourColor.Bulk.Hyb"
    | _ => false
  unless repairs == [``Bulk.Hyb094.reducible] do
    throwError m!"Expected only configuration95's repair; found {repairs}"
  logInfo m!"Contraction descent: {contracts.length} roots; {all.toList.length} declarations; \
    only the original R095 certificate, standard axioms."
