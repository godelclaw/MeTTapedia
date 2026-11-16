import MettapediaFourColor.NativeCoreUpperReduction
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.CoreQuotientUpperDegree.degree_le,
    ``FourColor.CoreQuotientUpperDegree.wheel,
    ``FourColor.NativeCoreFourUpper.degree_balance,
    ``FourColor.NativeCoreFourUpper.upper,
    ``FourColor.NativeCoreFourUpper.supplied_low,
    ``FourColor.NativeCoreTwoUpper.upper,
    ``FourColor.NativeCoreTwoUpper.supplied_low,
    ``FourColor.NativeCoreUpperReduction.four_fold,
    ``FourColor.NativeCoreUpperReduction.two_deletion]
  let forbidden := [`FourColor.NativeCoreCurvature.supplied_low,
    `FourColor.NativeCoreCurvature.budget, `FourColor.CoreFringeCurvature.supplied_low,
    `FourColor.CoreFringeCurvature.spherical_supplier, `FourColor.CoreFringeCurvature.remote_budget,
    `sorryAx, `Lean.ofReduceBool, `FourColor.Bulk,
    `FourColor.Present, `FourColor.Configurations,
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
    if root == ``FourColor.NativeCoreUpperReduction.four_fold then
      for required in [``FourColor.NativeCoreFourUpper.degree_balance,
        ``FourColor.NativeCoreFourUpper.upper,
        ``FourColor.NativeCoreFourUpper.supplied_low,
        ``FourColor.NativeCoreFourFold.remote_minimum,
        ``FourColor.NativeCoreFourFold.remote_fives,
        ``FourColor.EulerianFourStar.sphere_reduced,
        ``FourColor.EulerianFourStar.reduced_dart_count,
        ``FourColor.FourFoldFourColouring.reconstruct] do
        unless seen.contains required do
          throwError m!"Missing original-budget preservation or whole fold witness: {required}"
    if root == ``FourColor.NativeCoreUpperReduction.two_deletion then
      for required in [``FourColor.NativeCoreTwoUpper.upper,
        ``FourColor.NativeCoreTwoUpper.supplied_low,
        ``FourColor.NativeCoreTwoStar.remote_minimum,
        ``FourColor.NativeCoreTwoStar.remote_fives,
        ``FourColor.EulerianTwoStar.sphere_reduced,
        ``FourColor.EulerianTwoStar.dart_count_reduced,
        ``FourColor.NativeCoreTwoStar.reconstruct] do
        unless seen.contains required do
          throwError m!"Missing original-budget preservation or whole deletion witness: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Native upper-six core: {roots.length} roots; {all.toList.length} declarations. \
    Standard axioms only. Folds and degree-two deletions retain upper six, \
    remote minimum five and the original twelve-defect budget, and supply \
    another low fringe with whole witnesses and strict native dart descent. \
    No at-most-five threshold supplier is used. Degree-three continuation, \
    normalization and universal source coverage remain open."
