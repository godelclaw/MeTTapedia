import MettapediaFourColor.NativeFourContinuation
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [
    ``FourColor.NativeCycleFaceCut.triangle_cycle,
    ``FourColor.NativeCycleFaceCut.exists_cut,
    ``FourColor.NativeFaceSideRotation.facial_step,
    ``FourColor.NativeFaceSideRotation.opposite_card,
    ``FourColor.NativeFaceSideRotation.opposite_three,
    ``FourColor.NativeFaceSideRotation.cube,
    ``FourColor.NativeFaceSidePlanarity.euler,
    ``FourColor.NativeFaceSidePlanarity.geometry,
    ``FourColor.NativeFaceSideShore.graphIso,
    ``FourColor.NativeFaceSideShore.degree_unchanged,
    ``FourColor.NativeBlockedTriangleSplit.exists_face_cut,
    ``FourColor.NativeBlockedTriangleSplit.rim_sides,
    ``FourColor.NativeBlockedTriangleSplit.supplied,
    ``FourColor.NativeTriangleSideGeometry.spherical,
    ``FourColor.NativeTriangleSideGeometry.strict_darts,
    ``FourColor.NativeTriangleHubDegree.hub_three,
    ``FourColor.NativeTriangleCapFrame.orientation,
    ``FourColor.NativeTriangleCapFrame.boundary_iff,
    ``FourColor.NativeTriangleCapFrame.upper,
    ``FourColor.NativeTriangleCapFrame.remote_minimum,
    ``FourColor.NativeTriangleJointBudget.image_member,
    ``FourColor.NativeTriangleJointBudget.joint,
    ``FourColor.NativeTriangleJointBudget.interior_eq,
    ``FourColor.NativeTriangleContinuation.normalized_pair,
    ``FourColor.NativeTriangleContinuation.cap_colour,
    ``FourColor.NativeTriangleContinuation.reconstruct,
    ``FourColor.NativeTriangleContinuation.colourable_of_smaller,
    ``FourColor.NativeFourContinuation.legal_colourable,
    ``FourColor.NativeFourContinuation.colourable_of_smaller,
    ``FourColor.NativeFourContinuation.supplied]
  let forbidden := [`sorryAx, `Lean.ofReduceBool,
    `FourColor.NativeCoreCurvature.supplied_low,
    `FourColor.CoreFringeCurvature.supplied_low,
    `FourColor.CoreFringeCurvature.spherical_supplier,
    `FourColor.Bulk, `FourColor.Present, `FourColor.Configurations,
    `FourColor.theConfig, `FourColor.theRedpart, `FourColor.Discharge,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.TriangleChainComplete,
    `FourColor.P2Replay62, `FourColor.WheelComplete,
    `FourColor.DiamondProfileData, `FourColor.WheelRepairData,
    `FourColor.ExceptionalRepairData, `FourColor.NativePentacapReduction,
    `FourColor.check_reducible_valid, `FourColor.check_reducible_valid_num,
    `FourColor.check_reducible_valid_at,
    `FourColor.Hypermap.MinimalCounterExample, `FourColor.MinimalExceptionalEmbedding,
    `FourColor.ReferenceEvenWheelExclusion, `FourColor.ReferenceSixStarSupply,
    `Mettapedia.GraphTheory.FourColor.L0TwoFaceMinimumRepair,
    `Mettapedia.GraphTheory.FourColor.L0NativeTwoFaceRepair,
    (Name.str `Mettapedia.GraphTheory.FourColor.GoertzelV24TwoEdgeCutMinimality
      "GraphBackedVertexMinimalTaitCounterexample")]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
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
        if forbidden.any (·.isPrefixOf name) then
          throwError m!"Forbidden dependency in {root}: {name}"
        if let some info := env.find? name then
          todo := info.getUsedConstantsAsSet.toList ++ todo
    if root == ``FourColor.NativeFourContinuation.supplied then
      for required in [
        ``FourColor.NativeCycleFaceCut.exists_cut,
        ``FourColor.NativeFaceSidePlanarity.geometry,
        ``FourColor.NativeBlockedTriangleSplit.supplied,
        ``FourColor.NativeTriangleSideGeometry.strict_darts,
        ``FourColor.NativeTriangleJointBudget.joint,
        ``FourColor.NativeTriangleAdaptiveBudget.normalized_pair,
        ``FourColor.NativeOddPairExclusion.exclude,
        ``FourColor.NativeTriangleContinuation.reconstruct,
        ``FourColor.CliqueSeparatorColouring.reconstruct,
        ``FourColor.NativeTwoSeamContinuation.colourable_of_smaller,
        ``FourColor.NativeCoreFourUpper.supplied_low] do
        unless seen.contains required do
          throwError m!"Missing supplied four-star dependency: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Native supplied four-star continuation: {roots.length} roots; \
    {all.toList.length} declarations. Standard axioms only. Source geometry \
    constructs both smaller native caps, supplies their joint odd resource \
    and reconstructs one complete field after adaptive cleanup and strict \
    induction. Every noncore degree-four vertex is covered. Low-core \
    no-four continuation, small-source terminals and universal coverage \
    remain open."
