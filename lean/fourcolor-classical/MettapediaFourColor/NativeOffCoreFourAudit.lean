import MettapediaFourColor.NativeOffCoreFourContinuation
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [
    ``FourColor.NativeOffCoreFourDegree.odd_label,
    ``FourColor.NativeOffCoreFourDegree.odd_away,
    ``FourColor.NativeOffCoreFourDegree.merged_degree,
    ``FourColor.NativeOffCoreFourDegree.remaining_degree,
    ``FourColor.NativeOffCoreFourDegree.original_away,
    ``FourColor.NativeOffCoreFourDegree.upper,
    ``FourColor.NativeOffCoreFourDegree.blocking_edge,
    ``FourColor.NativeOffCoreFourDegree.supplied_low,
    ``FourColor.NativeOffCoreFourBudget.marker_balance,
    ``FourColor.NativeOffCoreFourBudget.odd_budget_exact,
    ``FourColor.NativeOffCoreFourBudget.odd_budget,
    ``FourColor.NativeOffCoreFourBudget.remote_degree,
    ``FourColor.NativeOffCoreFourBudget.remote_minimum,
    ``FourColor.NativeOffCoreFourContinuation.supplied_legal,
    ``FourColor.NativeOffCoreFourContinuation.normalized,
    ``FourColor.NativeOffCoreFourContinuation.reconstruct,
    ``FourColor.NativeOffCoreFourContinuation.colourable_of_smaller,
    ``FourColor.NativeOffCoreFourContinuation.original_orientation,
    ``FourColor.NativeOffCoreFourContinuation.original_blocked_colourable]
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
    if root == ``FourColor.NativeOffCoreFourContinuation.original_blocked_colourable then
      for required in [``FourColor.NativeOffCoreFourContinuation.original_orientation,
        ``FourColor.EulerianFourStarSupply.legal_pair,
        ``FourColor.EulerianFourStar.sphere_reduced,
        ``FourColor.EulerianFourStar.reduced_strict_darts,
        ``FourColor.NativeOffCoreFourDegree.merged_degree,
        ``FourColor.NativeOffCoreFourDegree.remaining_degree,
        ``FourColor.NativeOffCoreFourDegree.blocking_edge,
        ``FourColor.NativeOffCoreFourDegree.supplied_low,
        ``FourColor.NativeOffCoreFourBudget.odd_budget_exact,
        ``FourColor.NativeOffCoreFourBudget.remote_degree,
        ``FourColor.NativeTwoNormalization.normalize,
        ``FourColor.FourFoldFourColouring.reconstruct] do
        unless seen.contains required do
          throwError m!"Missing native off-core continuation: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Native off-core continuation: {roots.length} roots; \
    {all.toList.length} declarations. Standard axioms only. The old marker \
    survives, the other opposite pair has a geometric legal-fold supplier, \
    the degree-sum guard retains the noncore upper bound, and the blocking \
    edge supplies a low successor. Exact odd budget and strict cleanup are \
    proved. Universal guard supply, other stalls, small-source terminals \
    and full coverage remain open."
