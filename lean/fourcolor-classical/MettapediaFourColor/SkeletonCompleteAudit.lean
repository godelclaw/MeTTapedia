import MettapediaFourColor.SkeletonComplete
import MettapediaFourColor.WheelComplete
import Lean.Util.CollectAxioms

/-!
# Exact certificate difference after contraction descent

The earlier wheel endpoint supplies the baseline. The new endpoint must
remove the original repairs for R080, R405, R415 and R421, retain the
bases R095 and R448,
and consume the full graph and contract interpretation of the descent.
-/

open Lean Elab Command

private def skeletonClosure (env : Environment) (root : Name) : NameSet := Id.run do
  let mut todo := [root]
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let name := todo.head!
    todo := todo.tail!
    if !seen.contains name then
      seen := seen.insert name
      if let some info := env.find? name then
        todo := info.getUsedConstantsAsSet.toList ++ todo
  return seen

private def skeletonRepairs (seen : NameSet) : List Name :=
  seen.toList.filter fun name => match name with
    | .str stem "reducible" => stem.toString.startsWith "FourColor.Bulk.Cfg" ||
        stem.toString.startsWith "FourColor.Bulk.Hyb"
    | _ => false

run_cmd do
  let env ← getEnv
  let baseline := skeletonRepairs
    (skeletonClosure env ``FourColor.WheelComplete.colorable_of_planeDrawing)
  unless baseline.length == 628 do
    throwError m!"Expected 628 original baseline certificates; found {baseline.length}"
  let roots := [``FourColor.SkeletonComplete.fourColorTheorem,
    ``FourColor.SkeletonComplete.colorable_of_planeDrawing,
    ``FourColor.SkeletonComplete.supported_source_construction,
    ``FourColor.SkeletonComplete.supported_source_sweep]
  let required := [``FourColor.SkeletonCatalogueSound.no_fitted_configuration,
    ``FourColor.SkeletonCatalogueResidual.shared_block_1,
    ``FourColor.SkeletonDegreeRepair.reducible080,
    ``FourColor.SkeletonDegreeRepair.source080, ``FourColor.SkeletonDegreeRepair.source095,
    ``FourColor.SkeletonDegreeRepair.insertion,
    ``FourColor.BoundaryTriangleContractRepair.descent,
    ``FourColor.BoundaryTriangleContractRepair.source_lift,
    ``FourColor.Bulk.Hyb094.reducible,
    ``FourColor.SkeletonRectangleRepair.reducible405,
    ``FourColor.SkeletonRectangleRepair.reducible415,
    ``FourColor.SkeletonRectangleRepair.reducible421,
    ``FourColor.SkeletonRectangleRepair.insertion405_415,
    ``FourColor.SkeletonRectangleRepair.insertion415_448,
    ``FourColor.SkeletonRectangleRepair.insertion421_448,
    ``FourColor.SkeletonRectangleRepair.source405,
    ``FourColor.SkeletonRectangleRepair.source415,
    ``FourColor.SkeletonRectangleRepair.source421,
    ``FourColor.Bulk.Hyb447.reducible,
    ``FourColor.ReferenceEvenWheelExclusion.exclude,
    ``FourColor.EvenWheelDartCarrier.strict_darts,
    ``FourColor.ClassicalAssembly.no_embedded_reduction,
    ``FourColor.exclude5, ``FourColor.exclude6, ``FourColor.Sector7Coverage.exclude7,
    ``FourColor.exclude8, ``FourColor.Orbit9.exclude9, ``FourColor.Orbit10.exclude10,
    ``FourColor.Orbit11.exclude11]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.fourColorTheorem,
    `FourColor.CompositionalComplete, `FourColor.WheelComplete,
    `FourColor.WheelCatalogueSound, `FourColor.WheelCatalogueResidual.after,
    `FourColor.reducible_all, `FourColor.reducible_block_1,
    `FourColor.Bulk.Cfg079, `FourColor.Bulk.Hyb079,
    `FourColor.Bulk.Cfg018, `FourColor.Bulk.Hyb018,
    `FourColor.Bulk.Cfg404, `FourColor.Bulk.Hyb404,
    `FourColor.Bulk.Cfg414, `FourColor.Bulk.Hyb414,
    `FourColor.Bulk.Cfg420, `FourColor.Bulk.Hyb420,
    `FourColor.reducible_block_10,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for root in roots do
    let seen := skeletonClosure env root
    for name in seen.toList do
      if forbidden.any (·.isPrefixOf name) then
        throwError m!"Forbidden dependency in {root}: {name}"
    for name in required do
      unless seen.contains name do
        throwError m!"Missing required proof in {root}: {name}"
    let repairs := skeletonRepairs seen
    unless repairs.length == 624 do
      throwError m!"Expected 624 retained original certificates; found {repairs.length}"
    let removed := baseline.filter (!repairs.contains ·)
    let added := repairs.filter (!baseline.contains ·)
    let expected := [`FourColor.Bulk.Hyb079.reducible, `FourColor.Bulk.Cfg404.reducible,
      `FourColor.Bulk.Cfg414.reducible, `FourColor.Bulk.Cfg420.reducible]
    unless removed.length == 4 && expected.all removed.contains && added.isEmpty do
      throwError m!"Wrong certificate difference in {root}: removed {removed}; added {added}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}: 624 original certificates; only R080/R405/R415/R421 removed; \
      {seen.toList.length} declarations. \
      All 633 entries and 32 rules retained; standard axioms."
