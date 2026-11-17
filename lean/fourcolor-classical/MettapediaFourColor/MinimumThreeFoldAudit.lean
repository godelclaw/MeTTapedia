import MettapediaFourColor.MinimumThreeFoldConsumers
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.EulerianFourStar.no_two_return,
    ``FourColor.EulerianFourStar.chart_injective,
    ``FourColor.EulerianFourStarSupply.legal_pair,
    ``FourColor.EulerianFourStar.sphere_reduced,
    ``FourColor.FourFoldFourColouring.reconstruct,
    ``FourColor.NativeCoreUpperReduction.four_fold,
    ``FourColor.NativeCoreParity.four_parity,
    ``FourColor.NativeCoreParity.four_budget,
    ``FourColor.NativeCoreParity.four_budget_exact,
    ``FourColor.NativeCoreParity.two_parity,
    ``FourColor.NativeCoreParity.two_budget,
    ``FourColor.NativeCoreParity.zero_budget_even,
    ``FourColor.NativeCoreParity.zero_budget_colourable,
    ``FourColor.NativeCoreParity.no_four_core_bound,
    ``FourColor.NativeCoreParity.twelve_no_four_core_bound,
    ``FourColor.MinimumThreeFoldConsumers.four_colourable,
    ``FourColor.MinimumThreeFoldConsumers.finite_bipyramids,
    ``FourColor.MinimumThreeFoldConsumers.triangular_bipyramid,
    ``FourColor.EulerianColouring.three_colourable]
  let forbidden := [`FourColor.NativeCoreCurvature.supplied_low,
    `FourColor.CoreFringeCurvature.supplied_low,
    `FourColor.CoreFringeCurvature.spherical_supplier,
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
      for required in [``FourColor.EulerianFourStar.chart_injective,
        ``FourColor.EulerianFourStar.sphere_reduced,
        ``FourColor.EulerianFourStar.reduced_dart_count,
        ``FourColor.NativeCoreFourUpper.supplied_low,
        ``FourColor.FourFoldFourColouring.reconstruct] do
        unless seen.contains required do
          throwError m!"Missing native reduction or joint reconstruction: {required}"
    if root == ``FourColor.NativeCoreParity.four_budget then
      unless seen.contains ``FourColor.NativeCoreFourUpper.degree_balance do
        throwError "Odd budget must use actual native degree loss"
    if root == ``FourColor.NativeCoreParity.two_budget then
      unless seen.contains ``FourColor.EulerianTwoStar.removed_degree_even do
        throwError "Odd budget must use the actual even deleted multiplicity"
    if root == ``FourColor.NativeCoreParity.zero_budget_colourable then
      for required in [``FourColor.NativeCoreParity.zero_budget_even,
        ``FourColor.EulerianSphere.sum_degrees,
        ``FourColor.EulerianColouring.four_colourable] do
        unless seen.contains required do
          throwError m!"Missing independently supplied even terminal: {required}"
    if root == ``FourColor.NativeCoreParity.twelve_no_four_core_bound then
      unless seen.contains ``FourColor.EulerianSphere.curvature do
        throwError "Core bound must use actual spherical Euler curvature"
    if root == ``FourColor.MinimumThreeFoldConsumers.triangular_bipyramid then
      for required in [``FourColor.ParityPairReduction.four_colourable,
        ``FourColor.FourFoldParityDefects.even_reduced,
        ``FourColor.FourFoldFourColouring.reconstruct] do
        unless seen.contains required do
          throwError m!"Missing actual minimum-three consumer: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Minimum-three native folds: {roots.length} roots; {all.toList.length} declarations. \
    Standard axioms only. Legal folds permit three-valent vertices, preserve \
    actual geometry and shared reconstruction, and strictly reduce darts. \
    Folds and two-deletions retain total odd vertices outside the core. The \
    twelve-odd no-four core bound is conditional. Universal source supply \
    of that stronger budget, stalled-fringe selection and all terminals remain open."
