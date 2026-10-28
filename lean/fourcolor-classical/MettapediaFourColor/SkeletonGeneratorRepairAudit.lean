import MettapediaFourColor.SkeletonGeneratorRepair
import Lean.Util.CollectAxioms

/-!
# Audit of native skeleton generator contraction descent

All nine geometric arrows use retained original base repairs.
The alternate contractions are interpreted on complete fields and actual
ordered native rings, without the nine superseded certificates.
-/

open Lean Elab Command FourColor

run_cmd do
  let env ← getEnv
  let contracts : List (Name × List Name) := [
    (``SkeletonGeneratorInputs.numbered022, [``SkeletonGeneratorInputs.program022]),
    (``SkeletonGeneratorRepair.triangle022_095, []),
    (``SkeletonGeneratorRepair.reducible022,
      [``SkeletonGeneratorInputs.valid022, ``SkeletonGeneratorRepair.source022,
       ``SkeletonGeneratorRepair.insertion022_095, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift]),
    (``SkeletonGeneratorInputs.numbered081, [``SkeletonGeneratorInputs.program081]),
    (``SkeletonGeneratorRepair.triangle081_096, []),
    (``SkeletonGeneratorRepair.reducible081,
      [``SkeletonGeneratorInputs.valid081, ``SkeletonGeneratorRepair.source081,
       ``SkeletonGeneratorRepair.insertion081_096, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift]),
    (``SkeletonGeneratorInputs.numbered147, [``SkeletonGeneratorInputs.program147]),
    (``SkeletonGeneratorRepair.triangle147_187, []),
    (``SkeletonGeneratorRepair.reducible147,
      [``SkeletonGeneratorInputs.valid147, ``SkeletonGeneratorRepair.source147,
       ``SkeletonGeneratorRepair.insertion147_187, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift]),
    (``SkeletonGeneratorInputs.numbered149, [``SkeletonGeneratorInputs.program149]),
    (``SkeletonGeneratorRepair.triangle149_188, []),
    (``SkeletonGeneratorRepair.reducible149,
      [``SkeletonGeneratorInputs.valid149, ``SkeletonGeneratorRepair.source149,
       ``SkeletonGeneratorRepair.insertion149_188, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift]),
    (``SkeletonGeneratorInputs.numbered244, [``SkeletonGeneratorInputs.program244]),
    (``SkeletonGeneratorRepair.triangle244_254, []),
    (``SkeletonGeneratorRepair.reducible244,
      [``SkeletonGeneratorInputs.valid244, ``SkeletonGeneratorRepair.source244,
       ``SkeletonGeneratorRepair.insertion244_254, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift]),
    (``SkeletonGeneratorInputs.numbered361, [``SkeletonGeneratorInputs.program361]),
    (``SkeletonGeneratorRepair.triangle361_378, []),
    (``SkeletonGeneratorRepair.reducible361,
      [``SkeletonGeneratorInputs.valid361, ``SkeletonGeneratorRepair.source361,
       ``SkeletonGeneratorRepair.insertion361_378, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift]),
    (``SkeletonGeneratorInputs.numbered414, [``SkeletonGeneratorInputs.program414]),
    (``SkeletonGeneratorRepair.triangle414_455, []),
    (``SkeletonGeneratorRepair.reducible414,
      [``SkeletonGeneratorInputs.valid414, ``SkeletonGeneratorRepair.source414,
       ``SkeletonGeneratorRepair.insertion414_455, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift]),
    (``SkeletonGeneratorInputs.numbered416, [``SkeletonGeneratorInputs.program416]),
    (``SkeletonGeneratorRepair.triangle416_445, []),
    (``SkeletonGeneratorRepair.reducible416,
      [``SkeletonGeneratorInputs.valid416, ``SkeletonGeneratorRepair.source416,
       ``SkeletonGeneratorRepair.insertion416_445, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift]),
    (``SkeletonGeneratorInputs.numbered430, [``SkeletonGeneratorInputs.program430]),
    (``SkeletonGeneratorRepair.triangle430_456, []),
    (``SkeletonGeneratorRepair.reducible430,
      [``SkeletonGeneratorInputs.valid430, ``SkeletonGeneratorRepair.source430,
       ``SkeletonGeneratorRepair.insertion430_456, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift])]
  let forbidden := [
    `sorryAx, `Lean.ofReduceBool,
    `FourColor.fourColorTheorem, `FourColor.CompositionalComplete,
    `FourColor.WheelComplete, `FourColor.SkeletonComplete,
    `FourColor.reducible_all, `FourColor.Bulk.Cfg021,
    `FourColor.Bulk.Hyb021, `FourColor.Bulk.Cfg080,
    `FourColor.Bulk.Hyb080, `FourColor.Bulk.Cfg146,
    `FourColor.Bulk.Hyb146, `FourColor.Bulk.Cfg148,
    `FourColor.Bulk.Hyb148, `FourColor.Bulk.Cfg243,
    `FourColor.Bulk.Hyb243, `FourColor.Bulk.Cfg360,
    `FourColor.Bulk.Hyb360, `FourColor.Bulk.Cfg413,
    `FourColor.Bulk.Hyb413, `FourColor.Bulk.Cfg415,
    `FourColor.Bulk.Hyb415, `FourColor.Bulk.Cfg429,
    `FourColor.Bulk.Hyb429, `FourColor.WheelRepairData,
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
    ``Bulk.Cfg095.reducible,
    ``Bulk.Cfg186.reducible,
    ``Bulk.Cfg187.reducible,
    ``Bulk.Cfg253.reducible,
    ``Bulk.Cfg454.reducible,
    ``Bulk.Hyb094.reducible,
    ``Bulk.Hyb377.reducible,
    ``Bulk.Hyb444.reducible,
    ``Bulk.Hyb455.reducible]
  unless repairs.length == expected.length && expected.all repairs.contains do
    throwError m!"Unexpected retained base repairs: {repairs}"
  logInfo m!"Skeleton generator descent: {contracts.length} roots; \
    {all.toList.length} declarations; {repairs.length} original base repairs, standard axioms."
