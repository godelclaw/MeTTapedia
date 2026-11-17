import MettapediaFourColor.NativeTriangleAdaptiveBudget
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [
    ``FourColor.NativeOddPairSupply.odd_card_even,
    ``FourColor.NativeOddPairSupply.nonbase,
    ``FourColor.NativeOddPairSupply.low,
    ``FourColor.NativeOddPairEvenMoves.two_away,
    ``FourColor.NativeOddPairEvenMoves.two_only,
    ``FourColor.NativeOddPairEvenMoves.two_edge,
    ``FourColor.NativeOddPairEvenMoves.four_away,
    ``FourColor.NativeOddPairEvenMoves.away_fibre,
    ``FourColor.NativeOddPairEvenMoves.merged_fibre,
    ``FourColor.NativeOddPairEvenMoves.four_only,
    ``FourColor.NativeOddPairEvenMoves.four_edge,
    ``FourColor.NativeOddPairThreeMove.only_reduced,
    ``FourColor.NativeOddPairThreeMove.edge_reduced,
    ``FourColor.NativeOddPairExclusion.exclude,
    ``FourColor.NativeOddPairExclusion.odd_outside_clique,
    ``FourColor.NativeTriangleAdaptiveBudget.boundary_clique,
    ``FourColor.NativeTriangleAdaptiveBudget.interior_positive,
    ``FourColor.NativeTriangleAdaptiveBudget.exact_budget,
    ``FourColor.NativeTriangleAdaptiveBudget.retain_bound,
    ``FourColor.NativeTriangleAdaptiveBudget.delete_bound,
    ``FourColor.NativeTriangleAdaptiveBudget.paired_budgets,
    ``FourColor.NativeTriangleAdaptiveBudget.normalized,
    ``FourColor.NativeTriangleAdaptiveBudget.normalized_pair]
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
    if root == ``FourColor.NativeOddPairExclusion.exclude then
      for name in seen.toList do
        if [`FourColor.EulerianColouring, `FourColor.FourFoldFourColouring,
          `FourColor.NativeThreeStar.reconstruct, `FourColor.NativeCoreTwoStar.reconstruct].any
            (·.isPrefixOf name) then
          throwError m!"Colouring theorem in native odd-pair obstruction: {name}"
    if root == ``FourColor.NativeTriangleAdaptiveBudget.normalized_pair then
      for required in [``FourColor.NativeOddPairExclusion.exclude,
        ``FourColor.NativeOddPairSupply.low,
        ``FourColor.NativeOddPairEvenMoves.two_only,
        ``FourColor.NativeOddPairEvenMoves.four_only,
        ``FourColor.NativeOddPairThreeMove.only_reduced,
        ``FourColor.EulerianFourStarSupply.supplied_fold,
        ``FourColor.NativeTriangleAdaptiveBudget.exact_budget,
        ``FourColor.NativeTriangleAdaptiveBudget.interior_positive,
        ``FourColor.NativePaidThreeReduction.paid_budget,
        ``FourColor.NativePaidThreeReduction.supplied_low,
        ``FourColor.NativeTwoNormalization.normalize,
        ``FourColor.NativeHighCoreContinuation.prepend_three] do
        unless seen.contains required do
          throwError m!"Missing adaptive cap dependency: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Native triangle adaptive budget: {roots.length} roots; \
    {all.toList.length} declarations. Standard axioms only. Fisk's obstruction \
    is reconstructed by intrinsic native reductions. Each actual cap supplies \
    an interior odd witness. Joint interior counts fund adaptive retention \
    or paid deletion and minimum-three cleanup in both caps. Construction \
    of the ambient native triangle cut and its joint counting bridge remain \
    open, as do low-core stalls, small-source terminals and full coverage."
