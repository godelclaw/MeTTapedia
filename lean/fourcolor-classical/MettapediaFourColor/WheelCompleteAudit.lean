import MettapediaFourColor.WheelComplete
import MettapediaFourColor.Complete
import Lean.Util.CollectAxioms

/-!
# Exact dependency comparison of the two complete assemblies

The earlier complete endpoint supplies the measured baseline. Each new
endpoint must retain every residual certificate and shared repair, consume
the native wheel law, and remove exactly the original R019 dependency.
Only declarations reachable from an endpoint count as proof dependencies.
-/

open Lean Elab Command

private def wheelClosure (env : Environment) (root : Name) : NameSet := Id.run do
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

private def wheelReferenceRepairs (seen : NameSet) : List Name :=
  seen.toList.filter fun name => match name with
    | .str stem "reducible" =>
        stem.toString.startsWith "FourColor.Bulk.Cfg" ||
          stem.toString.startsWith "FourColor.Bulk.Hyb"
    | _ => false

run_cmd do
  let env ← getEnv
  let baseline := wheelReferenceRepairs
    (wheelClosure env ``FourColor.CompositionalComplete.colorable_of_planeDrawing)
  unless baseline.length == 629 do
    throwError m!"Expected the 629-certificate baseline; found {baseline.length}"
  let roots := [``FourColor.WheelComplete.fourColorTheorem,
    ``FourColor.WheelComplete.colorable_of_planeDrawing,
    ``FourColor.WheelComplete.supported_source_construction,
    ``FourColor.WheelComplete.supported_source_sweep]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.fourColorTheorem,
    `FourColor.CompositionalComplete, `FourColor.reducible_all,
    `FourColor.reducible_block_0, `FourColor.DiamondFamilyReducibility.first_block,
    `FourColor.DiamondFamilyReducibility.reducible_all,
    `FourColor.redpartSound_theRedpart,
    `FourColor.Bulk.Cfg000, `FourColor.Bulk.Cfg001,
    `FourColor.Bulk.Cfg002, `FourColor.Bulk.Cfg003,
    `FourColor.Bulk.Cfg018, `FourColor.Bulk.Hyb018,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `FourColor.P2Replay62]
  let required := [``FourColor.WheelCatalogueResidual.before,
    ``FourColor.WheelCatalogueResidual.after,
    ``FourColor.WheelCatalogueSound.no_fitted_configuration,
    ``FourColor.R019WheelRecognition.not_fit, ``FourColor.R019WheelQuiz.quiz_eq,
    ``FourColor.R019WheelQuiz.wheel, ``FourColor.ReferenceWheelReading.petal_degree,
    ``FourColor.ReferenceEvenWheelExclusion.exclude,
    ``FourColor.EvenWheelCarrierRepair.reconstruct,
    ``FourColor.EvenWheelListRepair.repair,
    ``FourColor.EvenWheelCarrierPlanar.planar_and_faithful,
    ``FourColor.EvenWheelDartCarrier.strict_darts,
    ``FourColor.DiamondProfileReducibility.reducible001,
    ``FourColor.DiamondProfileReducibility.reducible002,
    ``FourColor.DiamondProfileReducibility.reducible004,
    ``FourColor.TwoDiamondSplitRepair.reducible003,
    ``FourColor.ClassicalAssembly.no_embedded_reduction,
    ``FourColor.exclude5, ``FourColor.exclude6, ``FourColor.Sector7Coverage.exclude7,
    ``FourColor.exclude8, ``FourColor.Orbit9.exclude9, ``FourColor.Orbit10.exclude10,
    ``FourColor.Orbit11.exclude11]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for root in roots do
    let seen := wheelClosure env root
    for name in seen.toList do
      if forbidden.any (·.isPrefixOf name) then
        throwError m!"Forbidden dependency in {root}: {name}"
    for name in required do
      unless seen.contains name do
        throwError m!"Missing wheel, residual or coverage argument in {root}: {name}"
    let repairs := wheelReferenceRepairs seen
    unless repairs.length == 628 do
      throwError m!"Expected 628 original certificates in {root}; found {repairs.length}"
    let removed := baseline.filter (!repairs.contains ·)
    let added := repairs.filter (!baseline.contains ·)
    unless removed == [`FourColor.Bulk.Cfg018.reducible] && added.isEmpty do
      throwError m!"Wrong certificate difference in {root}: removed {removed}; added {added}"
    for i in List.range 633 do
      if i < 4 || i == 18 then continue
      let digits := toString i
      let suffix := String.ofList (List.replicate (3 - digits.length) '0') ++ digits
      let ordinary := Name.str (Name.str `FourColor.Bulk ("Cfg" ++ suffix)) "reducible"
      let hybrid := Name.str (Name.str `FourColor.Bulk ("Hyb" ++ suffix)) "reducible"
      unless seen.contains ordinary || seen.contains hybrid do
        throwError m!"Missing retained certificate at index {i} in {root}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}: 628 original certificates; R019 replaced by the uniform wheel law; \
      {seen.toList.length} declarations."
  logInfo "Exact baseline difference: only Bulk.Cfg018.reducible is removed. \
    All 633 coverage entries and seven arity presentations remain. Standard axioms only."
