import MettapediaFourColor.SkeletonThirdRepair
import Lean.Util.CollectAxioms

/-!
# Audit of native skeleton generator contraction descent

All ten geometric arrows use retained original base repairs.
The alternate contractions are interpreted on complete fields and actual
ordered native rings, without the ten superseded certificates.
-/

open Lean Elab Command FourColor

run_cmd do
  let env ← getEnv
  let contracts : List (Name × List Name) := [
    (``SkeletonThirdInputs.numbered103,
      [``SkeletonThirdInputs.program103]),
    (``SkeletonThirdRepair.triangle103_219,
      []),
    (``SkeletonThirdRepair.reducible103,
      [``SkeletonThirdInputs.valid103, ``SkeletonThirdRepair.source103,
       ``SkeletonThirdRepair.insertion103_219, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift]),
    (``SkeletonThirdInputs.numbered182,
      [``SkeletonThirdInputs.program182]),
    (``SkeletonThirdRepair.triangle182_219,
      []),
    (``SkeletonThirdRepair.reducible182,
      [``SkeletonThirdInputs.valid182, ``SkeletonThirdRepair.source182,
       ``SkeletonThirdRepair.insertion182_219, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift]),
    (``SkeletonThirdInputs.numbered192,
      [``SkeletonThirdInputs.program192]),
    (``SkeletonThirdRepair.triangle192_219,
      []),
    (``SkeletonThirdRepair.reducible192,
      [``SkeletonThirdInputs.valid192, ``SkeletonThirdRepair.source192,
       ``SkeletonThirdRepair.insertion192_219, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift]),
    (``SkeletonThirdInputs.numbered366,
      [``SkeletonThirdInputs.program366]),
    (``SkeletonThirdRepair.triangle366_585,
      []),
    (``SkeletonThirdRepair.reducible366,
      [``SkeletonThirdInputs.valid366, ``SkeletonThirdRepair.source366,
       ``SkeletonThirdRepair.insertion366_585, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift]),
    (``SkeletonThirdInputs.numbered431,
      [``SkeletonThirdInputs.program431]),
    (``SkeletonThirdRepair.triangle431_603,
      []),
    (``SkeletonThirdRepair.reducible431,
      [``SkeletonThirdInputs.valid431, ``SkeletonThirdRepair.source431,
       ``SkeletonThirdRepair.insertion431_603, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift]),
    (``SkeletonThirdInputs.numbered572,
      [``SkeletonThirdInputs.program572]),
    (``SkeletonThirdRepair.triangle572_580,
      []),
    (``SkeletonThirdRepair.reducible572,
      [``SkeletonThirdInputs.valid572, ``SkeletonThirdRepair.source572,
       ``SkeletonThirdRepair.insertion572_580, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift]),
    (``SkeletonThirdInputs.numbered577,
      [``SkeletonThirdInputs.program577]),
    (``SkeletonThirdRepair.triangle577_585,
      []),
    (``SkeletonThirdRepair.reducible577,
      [``SkeletonThirdInputs.valid577, ``SkeletonThirdRepair.source577,
       ``SkeletonThirdRepair.insertion577_585, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift]),
    (``SkeletonThirdInputs.numbered578,
      [``SkeletonThirdInputs.program578]),
    (``SkeletonThirdRepair.triangle578_587,
      []),
    (``SkeletonThirdRepair.reducible578,
      [``SkeletonThirdInputs.valid578, ``SkeletonThirdRepair.source578,
       ``SkeletonThirdRepair.insertion578_587, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift]),
    (``SkeletonThirdInputs.numbered582,
      [``SkeletonThirdInputs.program582]),
    (``SkeletonThirdRepair.triangle582_587,
      []),
    (``SkeletonThirdRepair.reducible582,
      [``SkeletonThirdInputs.valid582, ``SkeletonThirdRepair.source582,
       ``SkeletonThirdRepair.insertion582_587, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift]),
    (``SkeletonThirdInputs.numbered598,
      [``SkeletonThirdInputs.program598]),
    (``SkeletonThirdRepair.triangle598_603,
      []),
    (``SkeletonThirdRepair.reducible598,
      [``SkeletonThirdInputs.valid598, ``SkeletonThirdRepair.source598,
       ``SkeletonThirdRepair.insertion598_603, ``BoundaryTriangleContractRepair.descent,
       ``BoundaryTriangleContractRepair.source_lift])]
  let forbidden := [
    `sorryAx, `Lean.ofReduceBool,
    `FourColor.fourColorTheorem, `FourColor.CompositionalComplete,
    `FourColor.WheelComplete, `FourColor.SkeletonComplete,
    `FourColor.reducible_all, `FourColor.Bulk.Cfg102,
    `FourColor.Bulk.Hyb102, `FourColor.Bulk.Cfg181,
    `FourColor.Bulk.Hyb181, `FourColor.Bulk.Cfg191,
    `FourColor.Bulk.Hyb191, `FourColor.Bulk.Cfg365,
    `FourColor.Bulk.Hyb365, `FourColor.Bulk.Cfg430,
    `FourColor.Bulk.Hyb430, `FourColor.Bulk.Cfg571,
    `FourColor.Bulk.Hyb571, `FourColor.Bulk.Cfg576,
    `FourColor.Bulk.Hyb576, `FourColor.Bulk.Cfg577,
    `FourColor.Bulk.Hyb577, `FourColor.Bulk.Cfg581,
    `FourColor.Bulk.Hyb581, `FourColor.Bulk.Cfg597,
    `FourColor.Bulk.Hyb597, `FourColor.WheelRepairData,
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
    ``Bulk.Hyb218.reducible,
    ``Bulk.Cfg579.reducible,
    ``Bulk.Hyb584.reducible,
    ``Bulk.Cfg586.reducible,
    ``Bulk.Hyb602.reducible]
  unless repairs.length == expected.length && expected.all repairs.contains do
    throwError m!"Unexpected retained base repairs: {repairs}"
  logInfo m!"Third skeleton descent: {contracts.length} roots; \
    {all.toList.length} declarations; {repairs.length} original base repairs, standard axioms."
