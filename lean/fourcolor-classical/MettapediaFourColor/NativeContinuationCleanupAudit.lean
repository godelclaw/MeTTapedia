import MettapediaFourColor.NativeReserveThreeContinuation
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.NativeTriangularMinimum.not_one,
    ``FourColor.NativeTriangularMinimum.minimum_two,
    ``FourColor.NativeTwoCoreRebase.remote_preimage,
    ``FourColor.NativeTwoCoreRebase.upper,
    ``FourColor.NativeTwoCoreRebase.remote_minimum,
    ``FourColor.NativeTwoCoreRebase.odd_budget,
    ``FourColor.NativeTwoCoreRebase.reduction,
    ``FourColor.NativeTwoContinuation.selected,
    ``FourColor.NativeTwoNormalization.size_le,
    ``FourColor.NativeTwoNormalization.strict_of_steps,
    ``FourColor.NativeTwoNormalization.identity,
    ``FourColor.NativeTwoNormalization.prepend,
    ``FourColor.NativeTwoNormalization.normalize,
    ``FourColor.NativeHighCoreContinuation.prepend_three,
    ``FourColor.NativeHighCoreContinuation.paid_normalized,
    ``FourColor.NativeHighCoreContinuation.joint_normalized,
    ``FourColor.NativeHighCoreContinuation.supplied,
    ``FourColor.NativeReserveThreeContinuation.low_survives,
    ``FourColor.NativeReserveThreeContinuation.normalized,
    ``FourColor.NativeReserveThreeContinuation.supplied]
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
    if root == ``FourColor.NativeTwoNormalization.normalize then
      for required in [``FourColor.NativeTwoContinuation.selected,
        ``FourColor.NativeTriangularMinimum.not_one,
        ``FourColor.NativeTwoCoreRebase.remote_preimage,
        ``FourColor.NativeTwoCoreRebase.odd_budget,
        ``FourColor.EulerianTwoStar.sphere_reduced,
        ``FourColor.EulerianTwoStar.dart_count_reduced,
        ``FourColor.NativeCoreTwoUpper.supplied_low,
        ``FourColor.NativeCoreParity.two_budget,
        ``FourColor.NativeTwoNormalization.prepend,
        ``FourColor.NativeCoreTwoStar.reconstruct] do
        unless seen.contains required do
          throwError m!"Missing terminating native cleanup: {required}"
    if root == ``FourColor.NativeHighCoreContinuation.supplied then
      for required in [``FourColor.NativeTwelveOddReduction.supplied,
        ``FourColor.NativeJointEarSupply.triple_packing,
        ``FourColor.NativeTwoNormalization.normalize,
        ``FourColor.NativeHighCoreContinuation.prepend_three,
        ``FourColor.NativeThreeStar.reconstruct,
        ``FourColor.NativeThreeStar.dart_count] do
        unless seen.contains required do
          throwError m!"Missing closed high-core continuation: {required}"
    if root == ``FourColor.NativeReserveThreeContinuation.supplied then
      for required in [``FourColor.NativeReserveThreeContinuation.low_survives,
        ``FourColor.NativeThreeStarOddBudget.unpaid_budget,
        ``FourColor.NativeThreeStar.degree_loss,
        ``FourColor.NativeThreeStar.induced_adjacency,
        ``FourColor.NativeTwoNormalization.normalize,
        ``FourColor.NativeHighCoreContinuation.prepend_three,
        ``FourColor.NativeThreeStar.reconstruct] do
        unless seen.contains required do
          throwError m!"Missing actual spare-slot continuation: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Native continuation cleanup: {roots.length} roots; \
    {all.toList.length} declarations. Standard axioms only. Actual two-star \
    cleanup terminates, permits deletion of the marker, retains the low \
    fringe and curvature frame, and reconstructs whole colourings with \
    retained dart ancestry. High-core paid/joint moves close back into \
    minimum-three geometry. A spare odd slot and coexisting three/four \
    vertices supply another strict continuation. Universal blocked-fold \
    selection, low-core stalls and original terminal coverage remain open."
