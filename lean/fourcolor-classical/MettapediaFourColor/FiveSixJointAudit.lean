import MettapediaFourColor.FiveSixEighteen
import MettapediaFourColor.EighteenContact
import MettapediaFourColor.ContactControl
import MettapediaFourColor.CylinderCut
import MettapediaFourColor.SpokeProjection
import MettapediaFourColor.ContactPairChain
import MettapediaFourColor.FiveSixJointInduction
import MettapediaFourColor.TwoTipBalancedCutAudit
import MettapediaFourColor.SparseOddWheelFanColouring
import MettapediaFourColor.SparseMidpointControl
import MettapediaFourColor.FewEarSubcubicExamples
import MettapediaFourColor.FewEarMixedFanControl
import MettapediaFourColor.TriangleFrontEdgeZone
import MettapediaFourColor.TriangleFrontThreeStars
import MettapediaFourColor.FiveCylinderLocality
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
  let closed := [``SixContactCycle.owner, ``SixContactCycle.shared_inj,
    ``SixContactCycle.distinct, ``SixContactCycle.exhaustive, ``SixContactCycle.rigid,
    ``SixContactCycle.no_five, ``SixContactCycle.two_of_gap,
    ``SixContactCycle.ring, ``SixContactCycle.no_four, ``SixContactCycle.different,
    ``SixContactCycle.flanks, ``SixContactCycle.complete, ``SixContactCycle.across,
    ``SixContactCycle.positions, ``SixContactCycle.recognize, ``FiveSixEighteen.frame,
    ``ContactBelt.periodic, ``ContactBelt.valid,
    ``ContactBelt.strict_darts, ``ContactBelt.lift, ``ContactBelt.colourable,
    ``EighteenContact.sphere, ``EighteenContact.degrees, ``EighteenContact.contact,
    ``EighteenContact.ring_exact, ``EighteenContact.no_matched_six, ``EighteenContact.stuck,
    ``ContactBelt.on_roles, ``ContactBelt.proper_roles, ``ContactBelt.palette_iff,
    ``EighteenContact.all_pairs, ``EighteenContact.palette,
    ``EighteenContact.smaller, ``EighteenContact.colourable,
    ``ContactSelection.second_gap, ``ContactSelection.five_le,
    ``ContactSelection.small_contacts, ``ContactSelection.rim, ``ContactCycle.eleven,
    ``NativeRimCut.no_corner, ``NativeRimCut.escape, ``NativeRimCut.heptagonal,
    ``HeptagonalShell.thirteen, ``HeptagonalShell.second_six, ``OneEarSize.lower,
    ``FewEarSize.lower, ``SixteenContact.leaf, ``FiniteCylinder.Cut.exact_cut,
    ``FiniteCylinder.Cut.states, ``FiniteCylinder.Cut.short,
    ``FaceSaturation.wings, ``FaceSaturation.lift_edge, ``FaceSaturation.onto,
    ``FiveRimAntiprismRecognition.copy_of_pole, ``FiveRimSaturation.tight_of_pole,
    ``FiveRimSaturation.tight, ``FiveRimSaturation.colourable, ``FiveRimSaturation.next_six,
    ``WingCoverage.overlap, ``WingCoverage.extend, ``WingCoverage.seeded, ``WingCoverage.paired,
    ``TwoRingPalette.extend_profile, ``TwoRingPalette.extend,
    ``FiveSixFifteen.extend_tail, ``FiveSixFifteen.two_left,
    ``FiveSixFifteen.supplied, ``FiveSixFifteen.colourable,
    ``FiveSixCoverage.contact_bounds, ``FiveSixCoverage.connected_star,
    ``FiveSixCoverage.paired_star, ``FiveSixCoverage.limits, ``SpokeProjection.impossible,
    ``SixteenContact.sphere, ``SixteenContact.degrees, ``SixteenContact.sixes,
    ``SixteenContact.no_all_five, ``SixteenContact.report, ``SixteenContact.join,
    ``SixteenContact.exact_relation, ``SixteenContact.forget_order_fails,
    ``SixteenContact.one_copy, ``SixteenContact.chain_iff,
    ``NativeSmallSeamGeometry.degree_sum,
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
    ``FewEarMixedFanControl.source_reduction,
    ``FiveBandPalette.band_cost, ``FiveBandPalette.end_cost, ``FiveBandPalette.both_cost,
    ``FiveCylinderPalette.fits, ``FiveCylinderPalette.assemble,
    ``FiveCylinderPalette.minimum, ``PolygonSupportMinimum.localized_iff,
    ``PolygonSupportMinimum.realize, ``PolygonSupportMinimum.lower_bound,
    ``FiveCylinderPalette.necessary, ``FiveCylinderPalette.sharp,
    ``FiveCylinderPalette.crossing, ``FiveCylinderPalette.stars, ``FiveCylinderPalette.hubs_spread,
    ``TriangleFront.forest_test, ``TriangleFront.exact_test, ``TriangleFront.excludes,
    ``TriangleFront.simultaneously, ``TriangleFront.contacts_iff,
    ``TriangleFront.strict_darts, ``TriangleFront.reduction, ``TriangleFront.mandatory,
    ``TriangleFront.Sweep.trim_iff, ``TriangleFront.Sweep.unique_support,
    ``TriangleFront.supports_iff, ``TriangleFront.pentagon_hit,
    ``TriangleFront.funnel_sound, ``TriangleFrontExamples.sphere,
    ``TriangleFrontExamples.degrees, ``TriangleFrontExamples.no_matched_six,
    ``TriangleFrontExamples.covers_both, ``TriangleFrontExamples.impossible,
    ``TriangleFrontExamples.selected, ``TriangleFrontExamples.advances,
    ``TriangleFrontExamples.parent_readback, ``TriangleFrontEdgeZone.size,
    ``TriangleFrontEdgeZone.advances, ``TriangleFrontEdgeZone.parent,
    ``TriangleFrontEdgeZone.sharp, ``TriangleFrontThreeStars.sizes,
    ``TriangleFrontThreeStars.sharp, ``NativeEarTriangleFront.reduction]
  let bounded := [``FiveSixEighteen.colourable, ``FiveSixEighteen.at_eighteen,
    ``FiveSixSeventeen.through_ninety,
    ``FiveSixSeventeen.bounded, ``FiveSixSeventeen.colourable,
    ``SixteenContact.by_contact]
  let roots := closed ++ bounded ++ [``FiveSixEighteen.component, ``FiveSixEighteen.no_six,
    ``FiveSixEighteen.residual_size,
    ``ContactSelection.small_cluster,
    ``ContactCycle.threshold, ``FiveSixSeventeen.supplied, ``FiveSixSeventeen.jointly,
    ``OriginalWheelSimpleEntry.supplied_of_star,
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
  let mustUse := [
    (``FiveSixEighteen.component, [``SixContactCycle.rigid, ``SixContactCycle.exhaustive,
      ``SixContactCycle.neighbours, ``SixContactCycle.distinct, ``SixContactCycle.private_position,
      ``SixContactCycle.shared_inj, ``ContactBelt.colourable, ``ContactSelection.reduce]),
    (``FiveSixEighteen.no_six, [``SixContactCycle.rigid, ``SixContactCycle.ring]),
    (``FiveSixEighteen.colourable, [``FiveSixEighteen.at_eighteen, ``FiveSixEighteen.frame,
      ``SixContactCycle.ring, ``SixContactCycle.no_five, ``SixContactCycle.no_four,
      ``SixContactCycle.recognize, ``SixContactCycle.positions, ``SixContactCycle.across,
      ``ContactBelt.colourable, ``ContactBelt.lift, ``ContactBelt.periodic,
      ``ContactSelection.reduce, ``FiveSixSeventeen.through_ninety, ``OneEarSize.lower]),
    (``FiveSixEighteen.residual_size, [``FiveSixEighteen.frame, ``SixContactCycle.complete]),
    (``EighteenContact.palette, [``ContactBelt.on_roles, ``ContactBelt.proper_roles,
      ``ContactBelt.palette_iff, ``EighteenContact.all_pairs]),
    (``EighteenContact.colourable, [``ContactBelt.periodic, ``ContactBelt.valid,
      ``ContactBelt.retained, ``ContactBelt.lift, ``IndependentThreeColourExtension.reconstruct]),
    (``EighteenContact.smaller, [``ContactBelt.strict_darts, ``EighteenContact.frame]),
    (``FiveSixSeventeen.through_ninety, [``OneEarSize.lower, ``HeptagonalShell.second_six,
      ``HeptagonalShell.thirteen, ``EvenWheelBoundaryReading.boundary_injective,
      ``NativeRimCut.heptagonal, ``NativeRimCut.escape, ``NativeRimCut.no_corner,
      ``NativeFourCycleChord.four_cycle_chord_of_cyclic_five]),
    (``FiveSixSeventeen.colourable,
      [``FiveSixSeventeen.bounded, ``Nat.strong_induction_on, ``FewEarSize.lower,
       ``NativeFewEarFrontier.supplied, ``FiveSixFifteen.colourable,
       ``ContactCycle.eleven, ``ContactSelection.second_gap, ``ContactSelection.rim,
       ``SingleSixAdjacentFanNormalization.strict_darts,
       ``SingleSixAdjacentFanNormalization.reconstruct,
       ``LocalMatchedWheelContinuation.supplied, ``JointWheelReconstruction.reconstruct]),
    (``SixteenContact.by_contact, [``SixteenContact.leaf, ``ContactSelection.reduce]),
    (``FiveSixSeventeen.jointly, [``FiveSixJointInduction.continueJointly,
      ``FiveSixSeventeen.refine_source, ``ContactBelt.colourable,
      ``ContactCycle.eleven, ``FiveSixSeventeen.Finish]),
    (``NativeOffCoreParallelExclusion.away,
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
    (``FiveCylinderPalette.minimum,
      [``FiveBandPalette.band_cost, ``FiveBandPalette.end_cost, ``FiveBandPalette.both_cost,
        ``FiveCylinderPalette.fits, ``FiveCylinderPalette.assemble, ``FiveCylinderPalette.optimum]),
    (``FiveCylinderPalette.necessary,
      [``FiveCylinderPalette.minimum, ``PolygonSupportMinimum.lower_bound,
        ``PolygonHoleBatch.Output.reconstruct_kept, ``PolygonHoleBatch.Output.reconstruct_removed]),
    (``FiveCylinderPalette.sharp,
      [``FiveCylinderPalette.minimum, ``PolygonSupportMinimum.realize,
        ``ColouredHoleBatch.joint_choice,
        ``PolygonHoleBatch.Output.reconstruct_kept, ``PolygonHoleBatch.Output.reconstruct_removed,
        ``PolygonHoleBatch.Output.strict_darts]),
    (``FiveCylinderPalette.hubs_spread,
      [``FiveCylinderPalette.stars, ``FiveCylinderPalette.crossing, ``FiveBandPalette.band_cost,
        ``PolygonSupportMinimum.localized_iff]),
    (``TriangleFront.forest_test,
      [``TriangleFront.forest_boundary, ``TriangleFront.one_contact, ``TriangleFront.excludes]),
    (``TriangleFrontExamples.parent_readback,
      [``TriangleFront.simultaneously, ``NativeEarBatch.Form.reconstruct]),
    (``TriangleFrontEdgeZone.parent,
      [``TriangleFrontEdgeZone.selected, ``NativeEarBatch.Form.reconstruct]),
    (``TriangleFrontEdgeZone.sharp,
      [``TriangleFront.pentagon_hit, ``TriangleFront.Sweep.trim_iff,
        ``TriangleFront.Sweep.unique_support, ``TriangleFront.retained]),
    (``TriangleFrontThreeStars.sharp,
      [``TriangleFrontThreeStars.no_pair, ``TriangleFront.funnel_sound, ``TriangleFront.excludes,
        ``TriangleFront.Sweep.trim_iff, ``TriangleFront.Sweep.unique_support,
        ``TriangleFront.retained]),
    (``NativeEarTriangleFront.reduction,
      [``TriangleFront.reduction, ``TriangleFront.strict_darts, ``NativeEarBatch.Form.reconstruct]),
    (``FiveRimSaturation.colourable,
      [``NativeFivePortSourceColouring.colourable_of_unfilled,
        ``FiveRimAntiprismRecognition.colourable, ``FaceSaturation.onto,
        ``FiveRimAntiprismRecognition.copy_of_pole]),
    (``FiveSixCoverage.limits,
      [``FiveRimSaturation.next_six, ``FaceSaturation.lift_edge, ``WingCoverage.seeded,
        ``WingCoverage.paired, ``WingCoverage.overlap, ``FiveSixCoverage.six_next_six,
        ``SphericalSixStarSupply.defects_twelve]),
    (``SixteenContact.chain_iff,
      [``SixteenContact.one_copy, ``SixteenContact.exact_relation,
        ``SixteenContact.necessary, ``SixteenContact.join, ``SixteenContact.report,
        ``FiveRingReturn.pair]),
    (``FiveSixFifteen.colourable,
      [``FiveSixCoverage.contact_bounds, ``FiveRimSaturation.colourable,
        ``FiveSixFifteen.extend_tail, ``TwoRingPalette.extend_profile,
        ``Mettapedia.Cybernetics.DistinctionCalculus.PartitionedBoundary.complete_observe,
        ``FiveRimOuterGeometry.boundary_adj, ``FiveRimAnnulus.neighbours]),
    (``FiveSixJointInduction.colourable,
      [native, source, ``Nat.strong_induction_on, ``OriginalMatchedWheelColouring.supplied,
        ``NativeFewEarFrontier.supplied, ``FiveSixFifteen.colourable,
        ``NativeEarMidpointContinuation.colourable, ``NativeEarSubcubicContinuation.colourable,
        ``NativeEarFanContinuation.colourable, ``NativeEarTriangleFront.colourable,
        ``TriangleFront.colourable, ``FiveSixJointInduction.CloseFewEars,
        ``FiveSixJointInduction.CloseSmallSources, ``FiveSixCoverage.limits])]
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
    if root == ``FiveCylinderPalette.sharp || root == ``FiveCylinderPalette.minimum then
      for previous in [``FiveCylinder.all_rows_colourable,
          ``FiveCylinder.all_rows_polygon_reduction,
          ``FiveCylinder.four_colourable, ``FiveCylinder.exact_reduction] do
        if seen.contains previous then
          throwError m!"Unexpected previous cylinder solution in {root}: {previous}"
    if (`FourColor.FiveSixEighteen).isPrefixOf root then
      for name in seen do
        if [`FourColor.EighteenContact, `FourColor.SixteenContact].any (·.isPrefixOf name) then
          throwError m!"Example dependency in general theorem {root}: {name}"
    if bounded.contains root then
      for premise in [``FiveSixJointInduction.CloseFewEars,
          ``FiveSixJointInduction.CloseSmallSources,
          ``FiveSixJointInduction.ContinueSmallSources, ``FiveSixSeventeen.Finish] do
        if seen.contains premise then
          throwError m!"Open continuation in bounded result {root}: {premise}"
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
