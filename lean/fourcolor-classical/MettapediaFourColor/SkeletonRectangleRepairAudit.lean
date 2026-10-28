import MettapediaFourColor.SkeletonRectangleRepair
import Lean.Util.CollectAxioms

/-!
# Audit of both orders of the two-ear contraction descent

All four geometric arrows and both orders retain one original base repair.
The alternate contractions are interpreted on complete fields and actual
ordered native rings, without the three superseded certificates.
-/

open Lean Elab Command FourColor

run_cmd do
  let env ← getEnv
  let contracts : List (Name × List Name) := [
    (``SkeletonRectangleInputs.numbered405, [``SkeletonRectangleInputs.program405]),
    (``SkeletonRectangleInputs.numbered415, [``SkeletonRectangleInputs.program415]),
    (``SkeletonRectangleInputs.numbered421, [``SkeletonRectangleInputs.program421]),
    (``SkeletonRectangleInputs.numbered448, [``SkeletonRectangleInputs.program448]),
    (``SkeletonRectangleRepair.triangle405_415, []),
    (``SkeletonRectangleRepair.triangle405_421, []),
    (``SkeletonRectangleRepair.triangle415_448, []),
    (``SkeletonRectangleRepair.triangle421_448, []),
    (``SkeletonRectangleRepair.repair405,
      [``SkeletonRectangleRepair.insertion405_415, ``SkeletonRectangleRepair.insertion415_448,
        ``BoundaryTriangleContractRepair.descent, ``BoundaryTriangleContractRepair.source_lift]),
    (``SkeletonRectangleRepair.repair405_other_order,
      [``SkeletonRectangleRepair.insertion405_421, ``SkeletonRectangleRepair.insertion421_448,
        ``BoundaryTriangleContractRepair.descent, ``BoundaryTriangleContractRepair.source_lift]),
    (``SkeletonRectangleRepair.reducible405,
      [``SkeletonRectangleInputs.valid405, ``SkeletonRectangleRepair.source405,
        ``SkeletonRectangleRepair.repair405, ``Bulk.Hyb447.reducible]),
    (``SkeletonRectangleRepair.reducible415,
      [``SkeletonRectangleInputs.valid415, ``SkeletonRectangleRepair.source415,
        ``SkeletonRectangleRepair.repair415, ``Bulk.Hyb447.reducible]),
    (``SkeletonRectangleRepair.reducible421,
      [``SkeletonRectangleInputs.valid421, ``SkeletonRectangleRepair.source421,
        ``SkeletonRectangleRepair.repair421, ``Bulk.Hyb447.reducible])]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.fourColorTheorem,
    `FourColor.CompositionalComplete, `FourColor.WheelComplete, `FourColor.SkeletonComplete,
    `FourColor.reducible_all, `FourColor.Bulk.Cfg404, `FourColor.Bulk.Hyb404,
    `FourColor.Bulk.Cfg414, `FourColor.Bulk.Hyb414,
    `FourColor.Bulk.Cfg420, `FourColor.Bulk.Hyb420,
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
        throwError m!"Missing shared two-ear argument in {root}: {name}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  let repairs := all.toList.filter fun name => match name with
    | .str stem "reducible" => stem.toString.startsWith "FourColor.Bulk.Cfg" ||
        stem.toString.startsWith "FourColor.Bulk.Hyb"
    | _ => false
  unless repairs == [``Bulk.Hyb447.reducible] do
    throwError m!"Expected only configuration448's repair; found {repairs}"
  logInfo m!"Two-ear contraction descent: {contracts.length} roots; \
    {all.toList.length} declarations; only R448's original repair, standard axioms."
