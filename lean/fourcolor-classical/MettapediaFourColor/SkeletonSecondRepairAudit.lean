import MettapediaFourColor.SkeletonSecondRepair
import Lean.Util.CollectAxioms

/-!
# Audit of native skeleton generator contraction descent

All twelve geometric arrows use retained original base repairs.
The alternate contractions are interpreted on complete fields and actual
ordered native rings, without the twelve superseded certificates.
-/

open Lean Elab Command FourColor

run_cmd do
  let env ← getEnv
  let contracts : List (Name × List Name) := [
    (``SkeletonSecondRepair.rejectedDecoder329, []),
    (``SkeletonSecondRepair.rejectedNativeContract329, []),
    (``SkeletonSecondRepair.rejectedMarksExact329, []),
    (``SkeletonSecondRepair.rejectedDecoder340, []),
    (``SkeletonSecondRepair.rejectedNativeContract340, []),
    (``SkeletonSecondRepair.rejectedMarksExact340, []),
    (``SkeletonSecondRepair.rejectedSource329, []),
    (``SkeletonSecondRepair.rejectedSource340, []),
    (``SkeletonSecondInputs.numbered052,
      [``SkeletonSecondInputs.program052]),
    (``SkeletonSecondRepair.triangle052_073,
      []),
    (``SkeletonSecondRepair.reducible052,
      [``SkeletonSecondInputs.valid052, ``SkeletonSecondRepair.source052,
       ``SkeletonSecondRepair.insertion052_073, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift]),
    (``SkeletonSecondInputs.numbered054,
      [``SkeletonSecondInputs.program054]),
    (``SkeletonSecondRepair.triangle054_075,
      []),
    (``SkeletonSecondRepair.reducible054,
      [``SkeletonSecondInputs.valid054, ``SkeletonSecondRepair.source054,
       ``SkeletonSecondRepair.insertion054_075, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift]),
    (``SkeletonSecondInputs.numbered057,
      [``SkeletonSecondInputs.program057]),
    (``SkeletonSecondRepair.triangle057_358,
      []),
    (``SkeletonSecondRepair.reducible057,
      [``SkeletonSecondInputs.valid057, ``SkeletonSecondRepair.source057,
       ``SkeletonSecondRepair.insertion057_358, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift]),
    (``SkeletonSecondInputs.numbered058,
      [``SkeletonSecondInputs.program058]),
    (``SkeletonSecondRepair.triangle058_075,
      []),
    (``SkeletonSecondRepair.reducible058,
      [``SkeletonSecondInputs.valid058, ``SkeletonSecondRepair.source058,
       ``SkeletonSecondRepair.insertion058_075, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift]),
    (``SkeletonSecondInputs.numbered121,
      [``SkeletonSecondInputs.program121]),
    (``SkeletonSecondRepair.triangle121_144,
      []),
    (``SkeletonSecondRepair.reducible121,
      [``SkeletonSecondInputs.valid121, ``SkeletonSecondRepair.source121,
       ``SkeletonSecondRepair.insertion121_144, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift]),
    (``SkeletonSecondInputs.numbered122,
      [``SkeletonSecondInputs.program122]),
    (``SkeletonSecondRepair.triangle122_139,
      []),
    (``SkeletonSecondRepair.reducible122,
      [``SkeletonSecondInputs.valid122, ``SkeletonSecondRepair.source122,
       ``SkeletonSecondRepair.insertion122_139, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift]),
    (``SkeletonSecondInputs.numbered126,
      [``SkeletonSecondInputs.program126]),
    (``SkeletonSecondRepair.triangle126_145,
      []),
    (``SkeletonSecondRepair.reducible126,
      [``SkeletonSecondInputs.valid126, ``SkeletonSecondRepair.source126,
       ``SkeletonSecondRepair.insertion126_145, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift]),
    (``SkeletonSecondInputs.numbered329,
      [``SkeletonSecondInputs.program329]),
    (``SkeletonSecondRepair.triangle329_340,
      []),
    (``SkeletonSecondRepair.reducible329,
      [``SkeletonSecondInputs.valid329, ``SkeletonSecondRepair.source329,
       ``SkeletonSecondRepair.insertion329_340, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift]),
    (``SkeletonSecondInputs.numbered336,
      [``SkeletonSecondInputs.program336]),
    (``SkeletonSecondRepair.triangle336_357,
      []),
    (``SkeletonSecondRepair.reducible336,
      [``SkeletonSecondInputs.valid336, ``SkeletonSecondRepair.source336,
       ``SkeletonSecondRepair.insertion336_357, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift]),
    (``SkeletonSecondInputs.numbered337,
      [``SkeletonSecondInputs.program337]),
    (``SkeletonSecondRepair.triangle337_358,
      []),
    (``SkeletonSecondRepair.reducible337,
      [``SkeletonSecondInputs.valid337, ``SkeletonSecondRepair.source337,
       ``SkeletonSecondRepair.insertion337_358, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift]),
    (``SkeletonSecondInputs.numbered342,
      [``SkeletonSecondInputs.program342]),
    (``SkeletonSecondRepair.triangle342_358,
      []),
    (``SkeletonSecondRepair.reducible342,
      [``SkeletonSecondInputs.valid342, ``SkeletonSecondRepair.source342,
       ``SkeletonSecondRepair.insertion342_358, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift]),
    (``SkeletonSecondInputs.numbered402,
      [``SkeletonSecondInputs.program402]),
    (``SkeletonSecondRepair.triangle402_410,
      []),
    (``SkeletonSecondRepair.reducible402,
      [``SkeletonSecondInputs.valid402, ``SkeletonSecondRepair.source402,
       ``SkeletonSecondRepair.insertion402_410, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift])]
  let forbidden := [
    `sorryAx, `Lean.ofReduceBool,
    `FourColor.fourColorTheorem, `FourColor.CompositionalComplete,
    `FourColor.WheelComplete, `FourColor.SkeletonComplete,
    `FourColor.reducible_all, `FourColor.Bulk.Cfg051,
    `FourColor.Bulk.Hyb051, `FourColor.Bulk.Cfg053,
    `FourColor.Bulk.Hyb053, `FourColor.Bulk.Cfg056,
    `FourColor.Bulk.Hyb056, `FourColor.Bulk.Cfg057,
    `FourColor.Bulk.Hyb057, `FourColor.Bulk.Cfg120,
    `FourColor.Bulk.Hyb120, `FourColor.Bulk.Cfg121,
    `FourColor.Bulk.Hyb121, `FourColor.Bulk.Cfg125,
    `FourColor.Bulk.Hyb125, `FourColor.Bulk.Cfg328,
    `FourColor.Bulk.Hyb328, `FourColor.Bulk.Cfg335,
    `FourColor.Bulk.Hyb335, `FourColor.Bulk.Cfg336,
    `FourColor.Bulk.Hyb336, `FourColor.Bulk.Cfg341,
    `FourColor.Bulk.Hyb341, `FourColor.Bulk.Cfg401,
    `FourColor.Bulk.Hyb401, `FourColor.WheelRepairData,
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
    ``Bulk.Hyb072.reducible,
    ``Bulk.Cfg074.reducible,
    ``Bulk.Hyb138.reducible,
    ``Bulk.Hyb143.reducible,
    ``Bulk.Hyb144.reducible,
    ``Bulk.Cfg339.reducible,
    ``Bulk.Cfg356.reducible,
    ``Bulk.Cfg357.reducible,
    ``Bulk.Cfg409.reducible]
  unless repairs.length == expected.length && expected.all repairs.contains do
    throwError m!"Unexpected retained base repairs: {repairs}"
  logInfo m!"Second skeleton descent: {contracts.length} roots; \
    {all.toList.length} declarations; {repairs.length} original base repairs, standard axioms."
