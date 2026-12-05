import MettapediaFourColor.FiveSixJointInduction
import MettapediaFourColor.TwoTipBalancedCutAudit
import MettapediaFourColor.SparseOddWheelFanColouring
import MettapediaFourColor.SparseMidpointControl
import MettapediaFourColor.FewEarSubcubicExamples
import MettapediaFourColor.FewEarMixedFanControl
import Lean.Util.CollectAxioms

/-! Audit the strict descent, independently coloured bases, and remaining interfaces. -/
open Lean Elab Command
open FourColor

private def originalCertificate : Name → Bool
  | .str stem "reducible" =>
    stem.toString.startsWith "FourColor.Bulk.Cfg" || stem.toString.startsWith "FourColor.Bulk.Hyb"
  | _ => false

run_cmd do
  let env ← getEnv
  let closed := [``NativeSmallSeamGeometry.degree_sum,
    ``NativeOffCoreParallelExclusion.away, ``FiveRimAntiprismRecognition.colourable,
    ``SmallFiveSixBase.colourable, ``MidpointSubdivision.middle_next,
    ``MidpointSubdivision.midpoint_edge, ``MidpointSubdivision.simple,
    ``MidpointSubdivision.counts, ``MidpointSubdivision.geometry,
    ``MidpointSubdivision.strictDarts, ``MidpointSubdivision.marks_iff,
    ``MidpointSubdivision.unique, ``MidpointSubdivision.reconstruct_changed,
    ``MidpointSubdivision.colourable_of_small, ``NativeEarMidpointContinuation.child_size,
    ``SparseOddWheelFanColouring.reduction, ``SparseOddWheelFanColouring.colourable,
    ``SparseMidpointControl.saved_child_colourable, ``FaceCentreRimSupply.subcubic,
    ``SubcubicRimColouring.retained_colouring, ``SubcubicRimColouring.strict_darts,
    ``NativeEarSubcubicContinuation.reduction, ``NativeEarFanContinuation.reduction,
    ``FewEarSubcubicExamples.sphere, ``FewEarSubcubicExamples.ear_deletion,
    ``FewEarSubcubicExamples.no_midpoint, ``FewEarSubcubicExamples.reduces,
    ``FewEarSubcubicExamples.colourable, ``FewEarSubcubicObstruction.no_packing,
    ``FewEarMixedFanControl.retained_child_excludes_packing,
    ``FewEarMixedFanControl.source_reduction]
  let roots := closed ++ [``OriginalWheelSimpleEntry.supplied_of_star,
    ``OriginalSixStarColouring.no_residual, ``OriginalSixStarColouring.colourable_of_star,
    ``OriginalMatchedWheelColouring.supplied, ``NativeFourEarContinuation.colourable,
    ``NativeFewEarFrontier.supplied, ``MidpointSubdivision.colourable_of_smaller,
    ``NativeEarMidpointContinuation.colourable, ``FiveSixJointInduction.jointly,
    ``FiveSixJointInduction.colourable]
  let native := ``NativeTwoSeamContinuation.Smaller
  let source := ``NativeSourceReturnFrontier.SourceSmaller
  let forbidden := [`sorryAx, `Lean.ofReduceBool,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.TriangleChainComplete,
    `FourColor.Present, `FourColor.Reduce, `FourColor.Configurations,
    `FourColor.theConfigs, `FourColor.theRedpart, `FourColor.Discharge,
    `FourColor.theDrules, `FourColor.baseDrules, `FourColor.redpartSound_theRedpart,
    `FourColor.P2Replay62, `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `FourColor.Hypermap.MinimalCounterExample,
    `FourColor.GraphBackedVertexMinimalTaitCounterexample,
    `FourColor.checkCert_sound, `FourColor.check_reducible_valid,
    `FourColor.reducibility, `FourColor.reducible_all]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mustUse := [(``NativeOffCoreParallelExclusion.away,
      [``NativeFiveSixSeamSupply.degree_sum, ``NativeSmallSeamGeometry.degree_sum]),
    (``OriginalSixStarColouring.no_residual,
      [``OriginalWheelFlatBoundary.no_residual_for, ``OriginalSixStarColouring.flat]),
    (``OriginalSixStarColouring.colourable_of_star,
      [``OriginalSixStarColouring.no_residual, ``OriginalWheelNativeDomain.reconstruct]),
    (``NativeFourEarContinuation.colourable,
      [``TwoTipSeparatedContinuation.colourable_all, ``TwoTipPairedFan.reconstruct]),
    (``NativeFewEarFrontier.supplied,
      [``NativeOffCoreParallelExclusion.away, ``NativeFourEarContinuation.supplied,
        ``NativeSmallEarChordlessFrontier.supplied, ``NativeMixedEarFrontier.supplied]),
    (``SmallFiveSixBase.colourable,
      [``SphericalSixStarSupply.defects_twelve, ``FiveRimAntiprismRecognition.colourable,
        ``FiniteAntiprism.all_four_colourable]),
    (``MidpointSubdivision.geometry,
      [``MidpointSubdivision.counts, ``MidpointSubdivision.middle_next]),
    (``MidpointSubdivision.reconstruct_changed,
      [``MidpointSubdivision.reconstruct, ``MidpointSubdivision.midpoint_edge,
        ``MidpointSubdivision.contact_cases]),
    (``NativeEarMidpointContinuation.colourable,
      [source, ``MidpointSubdivision.colourable_of_smaller, ``NativeEarBatch.Form.reconstruct,
        ``MidpointSubdivision.strictDarts]),
    (``SparseOddWheelFanColouring.colourable,
      [``FanHoleBatch.ParityOutput.reconstruct, ``EulerianColouring.three_colourable]),
    (``SparseMidpointControl.saved_child_colourable,
      [``SparseMidpointControl.pattern, ``MidpointSubdivision.colourable_of_small,
        ``SmallFiveSixBase.colourable]),
    (``NativeEarSubcubicContinuation.reduction,
      [``SubcubicRimColouring.strict_darts, ``SubcubicRimColouring.retained_colouring,
        ``NativeEarBatch.Form.reconstruct]),
    (``NativeEarFanContinuation.reduction,
      [``FanHoleBatch.parity_output_exists, ``EulerianColouring.three_colourable,
        ``NativeEarBatch.Form.reconstruct]),
    (``FewEarSubcubicExamples.reduces,
      [``FaceCentreRimSupply.subcubic, ``SubcubicRimColouring.strict_darts,
        ``Mettapedia.GraphTheory.OrderedBoundaryColouring.coupled_extension_of_connected_deletion]),
    (``FewEarSubcubicExamples.no_midpoint, [``NativeEarMidpointContinuation.child_size]),
    (``FewEarSubcubicObstruction.no_packing, [``Fintype.card_le_of_injective]),
    (``FewEarMixedFanControl.source_reduction,
      [``FewEarMixedFanControl.reduction, ``NativeEarBatch.supplied,
        ``NativeEarBatch.Form.reconstruct, ``FanHoleBatch.parity_output_exists]),
    (``FiveSixJointInduction.colourable,
      [native, source, ``Nat.strong_induction_on, ``OriginalMatchedWheelColouring.supplied,
        ``NativeFewEarFrontier.supplied, ``SmallFiveSixBase.colourable,
        ``NativeEarMidpointContinuation.colourable, ``NativeEarSubcubicContinuation.colourable,
        ``NativeEarFanContinuation.colourable, ``FiveSixJointInduction.CloseFewEars,
        ``FiveSixJointInduction.CloseSmallSources])]
  let mut all : NameSet := {}
  for root in roots do
    let mut todo := [root]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let name := todo.head!
      todo := todo.tail!
      if !seen.contains name then
        seen := seen.insert name
        all := all.insert name
        if originalCertificate name || forbidden.any (·.isPrefixOf name) then
          throwError m!"Forbidden dependency in {root}: {name}"
        if let some declaration := env.find? name then
          todo := declaration.getUsedConstantsAsSet.toList ++ todo
    if closed.contains root && (seen.contains native || seen.contains source) then
      throwError m!"Unexpected induction premise in independent root {root}"
    for (consumer,dependencies) in mustUse do
      if consumer == root then
        for dependency in dependencies do
          unless seen.contains dependency do
            throwError m!"Missing required dependency in {root}: {dependency}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
  logInfo m!"Five/six joint induction: {roots.length} roots, \
    {all.toList.length} declarations, standard axioms only."
