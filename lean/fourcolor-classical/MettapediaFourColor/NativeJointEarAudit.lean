import MettapediaFourColor.NativeJointEarReduction
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.NativeJointEarSupply.marked_target_injective,
    ``FourColor.NativeJointEarSupply.triple_packing,
    ``FourColor.NativeJointEarSupply.supplied_darts,
    ``FourColor.NativeJointEarSupply.supplied_pair,
    ``FourColor.NativeJointEarGeometry.ear_outer_distinct,
    ``FourColor.NativeJointEarGeometry.pair_profile,
    ``FourColor.NativeJointEarGeometry.outer_degrees,
    ``FourColor.NativeJointEarGeometry.supplied_profile,
    ``FourColor.NativeTwoEarDeletion.second_degree,
    ``FourColor.NativeTwoEarDeletion.sphere,
    ``FourColor.NativeTwoEarDeletion.dart_count,
    ``FourColor.NativeTwoEarDeletion.reconstruct,
    ``FourColor.NativeTwoEarDeletion.preserves,
    ``FourColor.NativeTwoEarDeletion.supplied_connector,
    ``FourColor.NativeThreeStarOddBudget.unpaid_budget,
    ``FourColor.NativeTwoEarDeletion.odd_budget,
    ``FourColor.NativeJointEarReduction.supplied]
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
    if root == ``FourColor.NativeJointEarGeometry.supplied_profile then
      for required in [``FourColor.NativeJointEarSupply.triple_packing,
        ``FourColor.NativeThreeFringeSupply.curvature_balance,
        ``FourColor.NativeJointEarGeometry.pair_profile,
        ``FourColor.NativeJointEarGeometry.ear_outer_distinct] do
        unless seen.contains required do
          throwError m!"Missing native cyclic geometry: {required}"
    if root == ``FourColor.NativeJointEarReduction.supplied then
      for required in [``FourColor.NativeJointEarSupply.triple_packing,
        ``FourColor.NativeThreeFringeSupply.curvature_balance,
        ``FourColor.NativeJointEarSupply.marked_target_injective,
        ``FourColor.NativeTwoEarDeletion.sphere,
        ``FourColor.NativeTwoEarDeletion.dart_count,
        ``FourColor.NativeTwoEarDeletion.reconstruct,
        ``FourColor.NativeTwoEarDeletion.preserves,
        ``FourColor.NativeTwoEarDeletion.supplied_connector,
        ``FourColor.NativeThreeStarOddBudget.unpaid_budget,
        ``FourColor.NativePaidThreeReduction.paid_budget,
        ``FourColor.NativeTwoEarDeletion.odd_budget,
        ``FourColor.NativeThreeStar.degree_loss,
        ``FourColor.NativeThreeStar.sphere_reduced,
        ``FourColor.NativeThreeStar.reconstruct] do
        unless seen.contains required do
          throwError m!"Missing supplied native joint reduction: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Native joint ears: {roots.length} roots; {all.toList.length} declarations. \
    Standard axioms only. Actual cyclic packing supplies two distinct ears \
    around one core edge when O < m+6 and noncore ear neighbours are six. \
    Their joint native deletion preserves the sphere and remote curvature \
    frame, loses twelve darts, preserves the total odd budget, supplies an \
    actual degree-four core neighbour and reconstructs every whole smaller \
    colouring. Universal original-source selection, blocked folds and \
    terminals remain open."
