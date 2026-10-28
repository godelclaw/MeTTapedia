import MettapediaFourColor.ReflectionSkeletonRepair
import Lean.Util.CollectAxioms

/-!
# Audit of reflected native triangle repairs

Eight original repairs are replaced by the same contraction-descent law
and exact reflection transport. Every native lower quotient is validated.
-/

open Lean Elab Command FourColor

run_cmd do
  let env ← getEnv
  let contracts : List (Name × List Name) := [
    (``ReflectionSkeletonInputs.numbered018,
      [``ReflectionSkeletonInputs.program018]),
    (``ReflectionSkeletonRepair.triangle018_073,
      []),
    (``ReflectionSkeletonRepair.reducible018,
      [``ReflectionSkeletonInputs.valid018, ``ReflectionSkeletonRepair.source018,
       ``ReflectionSkeletonRepair.insertion018_073, ``BoundaryTriangleContractRepair.descent,
       ``KempeBoundaryReflection.transport_reverse, ``KempeBoundaryReflection.matching_reflection]),
    (``ReflectionSkeletonInputs.numbered051,
      [``ReflectionSkeletonInputs.program051]),
    (``ReflectionSkeletonRepair.triangle051_073,
      []),
    (``ReflectionSkeletonRepair.reducible051,
      [``ReflectionSkeletonInputs.valid051, ``ReflectionSkeletonRepair.source051,
       ``ReflectionSkeletonRepair.insertion051_073, ``BoundaryTriangleContractRepair.descent,
       ``KempeBoundaryReflection.transport_reverse, ``KempeBoundaryReflection.matching_reflection]),
    (``ReflectionSkeletonInputs.numbered084,
      [``ReflectionSkeletonInputs.program084]),
    (``ReflectionSkeletonRepair.triangle084_197,
      []),
    (``ReflectionSkeletonRepair.reducible084,
      [``ReflectionSkeletonInputs.valid084, ``ReflectionSkeletonRepair.source084,
       ``ReflectionSkeletonRepair.insertion084_197, ``BoundaryTriangleContractRepair.descent,
       ``KempeBoundaryReflection.transport_reverse, ``KempeBoundaryReflection.matching_reflection]),
    (``ReflectionSkeletonInputs.numbered148,
      [``ReflectionSkeletonInputs.program148]),
    (``ReflectionSkeletonRepair.triangle148_455,
      []),
    (``ReflectionSkeletonRepair.reducible148,
      [``ReflectionSkeletonInputs.valid148, ``ReflectionSkeletonRepair.source148,
       ``ReflectionSkeletonRepair.insertion148_455, ``BoundaryTriangleContractRepair.descent,
       ``KempeBoundaryReflection.transport_reverse, ``KempeBoundaryReflection.matching_reflection]),
    (``ReflectionSkeletonInputs.numbered191,
      [``ReflectionSkeletonInputs.program191]),
    (``ReflectionSkeletonRepair.triangle191_219,
      []),
    (``ReflectionSkeletonRepair.reducible191,
      [``ReflectionSkeletonInputs.valid191, ``ReflectionSkeletonRepair.source191,
       ``ReflectionSkeletonRepair.insertion191_219, ``BoundaryTriangleContractRepair.descent,
       ``KempeBoundaryReflection.transport_reverse, ``KempeBoundaryReflection.matching_reflection]),
    (``ReflectionSkeletonInputs.numbered335,
      [``ReflectionSkeletonInputs.program335]),
    (``ReflectionSkeletonRepair.triangle335_410,
      []),
    (``ReflectionSkeletonRepair.reducible335,
      [``ReflectionSkeletonInputs.valid335, ``ReflectionSkeletonRepair.source335,
       ``ReflectionSkeletonRepair.insertion335_410, ``BoundaryTriangleContractRepair.descent,
       ``KempeBoundaryReflection.transport_reverse, ``KempeBoundaryReflection.matching_reflection]),
    (``ReflectionSkeletonInputs.numbered370,
      [``ReflectionSkeletonInputs.program370]),
    (``ReflectionSkeletonRepair.triangle370_468,
      []),
    (``ReflectionSkeletonRepair.reducible370,
      [``ReflectionSkeletonInputs.valid370, ``ReflectionSkeletonRepair.source370,
       ``ReflectionSkeletonRepair.insertion370_468, ``BoundaryTriangleContractRepair.descent,
       ``KempeBoundaryReflection.transport_reverse, ``KempeBoundaryReflection.matching_reflection]),
    (``ReflectionSkeletonInputs.numbered418,
      [``ReflectionSkeletonInputs.program418]),
    (``ReflectionSkeletonRepair.triangle418_446,
      []),
    (``ReflectionSkeletonRepair.reducible418,
      [``ReflectionSkeletonInputs.valid418, ``ReflectionSkeletonRepair.source418,
       ``ReflectionSkeletonRepair.insertion418_446, ``BoundaryTriangleContractRepair.descent,
       ``KempeBoundaryReflection.transport_reverse, ``KempeBoundaryReflection.matching_reflection])]
  let forbidden := [
    `sorryAx, `Lean.ofReduceBool,
    `FourColor.fourColorTheorem, `FourColor.CompositionalComplete,
    `FourColor.WheelComplete, `FourColor.SkeletonComplete,
    `FourColor.reducible_all, `FourColor.Bulk.Cfg017,
    `FourColor.Bulk.Hyb017, `FourColor.Bulk.Cfg050,
    `FourColor.Bulk.Hyb050, `FourColor.Bulk.Cfg083,
    `FourColor.Bulk.Hyb083, `FourColor.Bulk.Cfg147,
    `FourColor.Bulk.Hyb147, `FourColor.Bulk.Cfg190,
    `FourColor.Bulk.Hyb190, `FourColor.Bulk.Cfg334,
    `FourColor.Bulk.Hyb334, `FourColor.Bulk.Cfg369,
    `FourColor.Bulk.Hyb369, `FourColor.Bulk.Cfg417,
    `FourColor.Bulk.Hyb417, `FourColor.WheelRepairData,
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
    ``Bulk.Hyb196.reducible,
    ``Bulk.Hyb218.reducible,
    ``Bulk.Cfg409.reducible,
    ``Bulk.Hyb445.reducible,
    ``Bulk.Cfg454.reducible,
    ``Bulk.Hyb467.reducible]
  unless repairs.length == expected.length && expected.all repairs.contains do
    throwError m!"Unexpected retained base repairs: {repairs}"
  logInfo m!"Reflected skeleton descent: {contracts.length} roots; \
    {all.toList.length} declarations; {repairs.length} original base repairs, standard axioms."
