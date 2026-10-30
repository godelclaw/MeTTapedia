import MettapediaFourColor.BoundaryTriangleExtensionComplete
import MettapediaFourColor.FanDegreeComplete
import Lean.Util.CollectAxioms

/-!
# Complete endpoint dependency difference for the extension chains

Every endpoint must retain the earlier proof while removing exactly the
five originals. The three dependent fan repairs must use the new
whole-contract chains. Imported but unused declarations earn no credit.
-/

open Lean Elab Command

private def extensionClosure (env : Environment) (root : Name) : NameSet := Id.run do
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

private def extensionOriginalRepairs (seen : NameSet) : List Name :=
  seen.toList.filter fun name => match name with
    | .str stem "reducible" => stem.toString.startsWith "FourColor.Bulk.Cfg" ||
        stem.toString.startsWith "FourColor.Bulk.Hyb"
    | _ => false

run_cmd do
  let env ← getEnv
  let pairs := [
    (``FourColor.BoundaryTriangleExtensionComplete.fourColorTheorem,
      ``FourColor.FanDegreeComplete.fourColorTheorem),
    (``FourColor.BoundaryTriangleExtensionComplete.colorable_of_planeDrawing,
      ``FourColor.FanDegreeComplete.colorable_of_planeDrawing),
    (``FourColor.BoundaryTriangleExtensionComplete.supported_source_construction,
      ``FourColor.FanDegreeComplete.supported_source_construction),
    (``FourColor.BoundaryTriangleExtensionComplete.supported_source_sweep,
      ``FourColor.FanDegreeComplete.supported_source_sweep)]
  let required := [``FourColor.BoundaryTriangleExtensionSound.redpart_sound,
    ``FourColor.BoundaryTriangleExtensionResidual.reducible, ``FourColor.R024FanRecognition.not_fit,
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
    ``FourColor.BoundaryTriangleContractRepair.descent,
    ``FourColor.BoundaryTriangleExtensionRepair.reducible324,
    ``FourColor.BoundaryTriangleExtensionRepair.reducible567,
    ``FourColor.BoundaryTriangleExtensionRepair.reducible622,
    ``FourColor.BoundaryTriangleExtensionRepair.reducible011,
    ``FourColor.BoundaryTriangleExtensionRepair.reducible027,
    ``FourColor.BoundaryTriangleExtensionRepair.reducible327,
    ``FourColor.BoundaryTriangleExtensionRepair.reducible570,
    ``FourColor.BoundaryTriangleExtensionRepair.reducible623,
    ``FourColor.ClassicalAssembly.no_embedded_reduction,
    ``FourColor.BoundaryTriangleExtensionInputs.valid324,
    ``FourColor.BoundaryTriangleExtensionInputs.valid567,
    ``FourColor.BoundaryTriangleExtensionInputs.valid622]
  let forbidden := [`sorryAx,
    `Lean.ofReduceBool,
    `FourColor.fourColorTheorem,
    `FourColor.ClassicalAssembly.no_minimalCounterExample,
    `FourColor.CompositionalComplete,
    `FourColor.WheelComplete,
    `FourColor.SkeletonComplete,
    `FourColor.FanComplete,
    `FourColor.FanDegreeComplete,
    `FourColor.FanDegreeCatalogueSound,
    `FourColor.FanDegreeCatalogueResidual.reducible,
    `FourColor.FanDegreeContractRepair,
    `FourColor.reducible_all,
    `FourColor.redpartSound_theRedpart,
    `FourColor.WheelRepairData,
    `FourColor.ExceptionalRepairData,
    `FourColor.Bulk.Cfg010,
    `FourColor.Bulk.Hyb010,
    `FourColor.Bulk.Cfg026,
    `FourColor.Bulk.Hyb026,
    `FourColor.Bulk.Cfg326,
    `FourColor.Bulk.Hyb326,
    `FourColor.Bulk.Cfg569,
    `FourColor.Bulk.Hyb569,
    `FourColor.Bulk.Cfg622,
    `FourColor.Bulk.Hyb622,
    `FourColor.Bulk.Cfg023,
    `FourColor.Bulk.Hyb023,
    `FourColor.Bulk.Cfg323,
    `FourColor.Bulk.Hyb323,
    `FourColor.Bulk.Cfg566,
    `FourColor.Bulk.Hyb566,
    `FourColor.Bulk.Cfg621,
    `FourColor.Bulk.Hyb621]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for (root, old) in pairs do
    let baseline := extensionOriginalRepairs (extensionClosure env old)
    unless baseline.length == 529 do
      throwError m!"Expected 529 original baseline certificates in {old}; found {baseline.length}"
    let seen := extensionClosure env root
    for name in seen.toList do
      if forbidden.any (·.isPrefixOf name) then
        throwError m!"Forbidden dependency in {root}: {name}"
    for name in required do
      unless seen.contains name do
        throwError m!"Missing native fan or retained shared repair in {root}: {name}"
    let repairs := extensionOriginalRepairs seen
    let removed := (baseline.filter (!repairs.contains ·)).mergeSort
      (fun a b => decide (a.toString ≤ b.toString))
    let added := repairs.filter (!baseline.contains ·)
    unless repairs.length == 524 &&
        removed == [`FourColor.Bulk.Cfg010.reducible,
          `FourColor.Bulk.Cfg026.reducible,
          `FourColor.Bulk.Cfg326.reducible,
          `FourColor.Bulk.Cfg569.reducible,
          `FourColor.Bulk.Cfg622.reducible] && added.isEmpty do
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
    logInfo m!"BOUNDARY_TRIANGLE_EXTENSION_COMPLETE_AUDIT {payload.compress}"
