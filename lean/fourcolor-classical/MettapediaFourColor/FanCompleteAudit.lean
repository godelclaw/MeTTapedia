import MettapediaFourColor.FanComplete
import MettapediaFourColor.SkeletonComplete
import Lean.Util.CollectAxioms

/-!
# Exact complete-assembly certificate difference for the native fan

Every endpoint must preserve the earlier skeleton assembly's independent
repairs except R024, and must consume the actual native fan reduction and
its shared witness. Imported but unreachable declarations earn no credit.
-/

open Lean Elab Command

private def fanClosure (env : Environment) (root : Name) : NameSet := Id.run do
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

private def fanOriginalRepairs (seen : NameSet) : List Name :=
  seen.toList.filter fun name => match name with
    | .str stem "reducible" => stem.toString.startsWith "FourColor.Bulk.Cfg" ||
        stem.toString.startsWith "FourColor.Bulk.Hyb"
    | _ => false

run_cmd do
  let env ← getEnv
  let pairs := [
    (``FourColor.FanComplete.fourColorTheorem, ``FourColor.SkeletonComplete.fourColorTheorem),
    (``FourColor.FanComplete.colorable_of_planeDrawing,
      ``FourColor.SkeletonComplete.colorable_of_planeDrawing),
    (``FourColor.FanComplete.supported_source_construction,
      ``FourColor.SkeletonComplete.supported_source_construction),
    (``FourColor.FanComplete.supported_source_sweep,
      ``FourColor.SkeletonComplete.supported_source_sweep)]
  let required := [``FourColor.FanCatalogueSound.redpart_sound,
    ``FourColor.FanCatalogueResidual.reducible, ``FourColor.R024FanRecognition.not_fit,
    ``FourColor.R024FanQuiz.quiz_eq, ``FourColor.R024FanQuiz.wheel,
    ``FourColor.ReferenceFanSevenExclusion.exclude,
    ``FourColor.ReferenceFanSevenExclusion.smaller,
    ``FourColor.ReferenceFanSevenExclusion.reconstruct,
    ``FourColor.GraphRotationTransport.pull, ``FourColor.GraphRotationTransport.sphere,
    ``FourColor.FanSevenMinimalModel.iso, ``FourColor.FanSevenMinimalModel.independent,
    ``FourColor.FanSevenExteriorConnected.connected,
    ``FourColor.FanSevenQuotient.strict_darts,
    ``FourColor.FanSevenSourceRepair.repair_of_separation,
    ``FourColor.ReferenceEvenWheelExclusion.exclude,
    ``FourColor.BoundaryTriangleContractRepair.descent]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.fourColorTheorem,
    `FourColor.ClassicalAssembly.no_minimalCounterExample,
    `FourColor.CompositionalComplete, `FourColor.WheelComplete, `FourColor.SkeletonComplete,
    `FourColor.SkeletonCatalogueSound, `FourColor.SkeletonCatalogueResidual.reducible,
    `FourColor.SkeletonCatalogueResidual.retained_22_48,
    `FourColor.Bulk.Cfg023.reducible, `FourColor.Bulk.Hyb023.reducible,
    `FourColor.reducible_all, `FourColor.redpartSound_theRedpart,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `FourColor.FanMixedPairNative, `FourColor.FanAllMiddleNative,
    `FourColor.FanSevenQuotientNative, `FourColor.FanSevenGeometricConsumers]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for (root, old) in pairs do
    let baseline := fanOriginalRepairs (fanClosure env old)
    unless baseline.length == 533 do
      throwError m!"Expected 533 original baseline certificates in {old}; found {baseline.length}"
    let seen := fanClosure env root
    for name in seen.toList do
      if forbidden.any (·.isPrefixOf name) then
        throwError m!"Forbidden dependency in {root}: {name}"
    for name in required do
      unless seen.contains name do
        throwError m!"Missing native fan or retained shared repair in {root}: {name}"
    let repairs := fanOriginalRepairs seen
    let removed := baseline.filter (!repairs.contains ·)
    let added := repairs.filter (!baseline.contains ·)
    unless repairs.length == 532 &&
        removed == [`FourColor.Bulk.Cfg023.reducible] && added.isEmpty do
      throwError m!"Wrong certificate difference in {root}: \
        {repairs.length} originals; removed {removed}; added {added}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    let payload := Json.mkObj [
      ("root", toJson root.toString), ("baseline_root", toJson old.toString),
      ("retained_original_certificates", toJson repairs.length),
      ("baseline_original_certificates", toJson baseline.length),
      ("removed_original_roots", toJson (removed.map Name.toString)),
      ("new_original_roots", toJson (added.map Name.toString)),
      ("used_declarations", toJson seen.toList.length)]
    logInfo m!"FAN_COMPLETE_AUDIT {payload.compress}"
