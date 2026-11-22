import MettapediaFourColor.OriginalTwoTipRecognition
import Lean.Util.CollectAxioms

/-! Audit of actual whole-model recognition and joint colouring reconstruction. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let geometric := [``FourColor.MixedRimStars.three,
    ``FourColor.MixedRimStars.five_neighbours,
    ``FourColor.MixedRimStars.six_neighbours,
    ``FourColor.MixedRimStars.boundary_ne_rim,
    ``FourColor.MixedRimStars.extra_ne_rim,
    ``FourColor.TwoTipFourIndices.slot_injective,
    ``FourColor.TwoTipFourIndices.slot_covers,
    ``FourColor.TwoTipFourIndices.slot_row,
    ``FourColor.TwoTipFourPartition.equiv,
    ``FourColor.PairedArcGeometry.attachments_iff,
    ``FourColor.TwoTipFourModel.iso,
    ``FourColor.TwoTipFourPreparation.tips_distinct,
    ``FourColor.TwoTipFourPreparation.tips_outside,
    ``FourColor.TwoTipFourPreparation.geometry,
    ``FourColor.TwoTipFourRecognition.Form,
    ``FourColor.TwoTipFourRecognition.iso,
    ``FourColor.TwoTipFourRecognition.of_ordered]
  let conditional := [``FourColor.TwoTipFourReconstruction.reconstruct,
    ``FourColor.OriginalTwoTipRecognition.supplied]
  let roots := geometric ++ conditional
  let forbidden := [`sorryAx, `Lean.ofReduceBool,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.TriangleChainComplete,
    `FourColor.Bulk, `FourColor.Present, `FourColor.Reduce,
    `FourColor.Configurations, `FourColor.theConfig, `FourColor.theRedpart,
    `FourColor.Discharge, `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `FourColor.P2Replay62, `FourColor.Hypermap.MinimalCounterExample,
    `FourColor.GraphBackedVertexMinimalTaitCounterexample,
    `FourColor.checkCert_sound, `FourColor.check_reducible_valid,
    `FourColor.reducibility, `FourColor.reducible_all]
  let recursion := [`FourColor.NativeTwoSeamContinuation.Smaller,
    `FourColor.NativeSourceReturnFrontier.SourceSmaller]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut all : NameSet := {}
  for root in roots do
    unless env.contains root do throwError m!"Missing actual two-tip recognition: {root}"
    let mut todo := [root]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let name := todo.head!
      todo := todo.tail!
      if !seen.contains name then
        seen := seen.insert name
        all := all.insert name
        if forbidden.any (·.isPrefixOf name) then
          throwError m!"Forbidden actual two-tip recognition dependency in {root}: {name}"
        if geometric.contains root && recursion.any (·.isPrefixOf name) then
          throwError m!"Recursive colouring hidden in actual two-tip geometry: {root}"
        if let some declaration := env.find? name then
          todo := declaration.getUsedConstantsAsSet.toList ++ todo
    if root == ``FourColor.TwoTipFourModel.iso then
      for required in [``FourColor.TwoTipFourPartition.equiv,
          ``FourColor.TwoTipFourIndices.slot_row,
          ``FourColor.PairedArcGeometry.attachments_iff,
          ``FourColor.MixedRimStars.five_neighbours] do
        unless seen.contains required do
          throwError m!"Missing complete source-star recognition: {required}"
    if root == ``FourColor.TwoTipFourReconstruction.reconstruct then
      for required in [``FourColor.TwoTipFourModel.iso,
          ``FourColor.TwoTipFourPreparation.geometry,
          ``FourColor.TwoTipFanQuotient.reconstruct,
          ``FourColor.TwoTipPairedFan.reconstruct,
          ``FourColor.SingletonKempeRecolour.recolour] do
        unless seen.contains required do
          throwError m!"Missing shared actual-source reconstruction: {required}"
    if root == ``FourColor.OriginalTwoTipRecognition.supplied then
      for required in [``FourColor.OriginalTwoTipEarFrontier.supplied,
          ``FourColor.TwoTipFourRecognition.of_ordered,
          ``FourColor.OriginalWheelNativeDomain.reconstruct] do
        unless seen.contains required do
          throwError m!"Missing original source recognition consumer: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected actual two-tip recognition axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Actual joint two-tip recognition: {roots.length} roots, \
    {all.toList.length} declarations. Standard axioms only. The complete \
    source graph and both shared paths are recognized, and actual six-valent \
    tips supply the single-exchange preparation. Complete quotient colourings \
    reconstruct the original graph under explicit independent attachments. \
    Attachment supply, planar quotient admission, full induction and original \
    small bases remain open."

#check FourColor.TwoTipFourModel.iso
#check FourColor.TwoTipFourReconstruction.reconstruct
#check FourColor.OriginalTwoTipRecognition.supplied
