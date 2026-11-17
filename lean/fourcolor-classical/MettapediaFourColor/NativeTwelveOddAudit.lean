import MettapediaFourColor.OriginalWheelNativeDomain
import MettapediaFourColor.NativeTwelveOddReduction
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.CoreWheelFacialDomain.free_quotient_injective,
    ``FourColor.CoreWheelFacialDomain.free_adjacent,
    ``FourColor.CoreWheelFacialDomain.core_lower,
    ``FourColor.CoreWheelFacialDomain.noncore_lower,
    ``FourColor.CoreWheelFacialDomain.minimum,
    ``FourColor.OriginalWheelNativeDomain.minimum,
    ``FourColor.OriginalWheelNativeDomain.supplied,
    ``FourColor.OriginalWheelNativeDomain.reconstruct,
    ``FourColor.NativeTwoEarDeletion.degree_balance,
    ``FourColor.NativeTwoEarDeletion.minimum_three,
    ``FourColor.NativeTwelveOddSupply.degrees,
    ``FourColor.NativeTwelveOddSupply.paid_or_isolated,
    ``FourColor.NativeTwelveOddSupply.high_core_pressure,
    ``FourColor.NativeTwelveOddSupply.pressure_failure_bound,
    ``FourColor.NativeTwelveOddSupply.alternative,
    ``FourColor.NativeTwelveOddReduction.remote_budget,
    ``FourColor.NativeTwelveOddReduction.paid,
    ``FourColor.NativeTwelveOddReduction.joint,
    ``FourColor.NativeTwelveOddReduction.supplied,
    ``FourColor.NativeTwelveOddReduction.low_core_or_reduction]
  let forbidden := [`FourColor.NativeDigonNormalization.normalize,
    `FourColor.OriginalWheelNormalization.original_alternative,
    `FourColor.NativeCoreCurvature.supplied_low,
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
    if root == ``FourColor.OriginalWheelNativeDomain.minimum then
      for required in [``FourColor.CoreWheelFacialDomain.free_quotient_injective,
        ``FourColor.CoreWheelFacialCounts.free_injective,
        ``FourColor.CoreWheelFacialDomain.core_lower,
        ``FourColor.CoreWheelFacialDomain.noncore_lower,
        ``FourColor.NativeWheelCurvature.simple_lower,
        ``FourColor.CoreWheelFacialParity.degree_loss] do
        unless seen.contains required do
          throwError m!"Missing actual native minimum-degree source: {required}"
    if root == ``FourColor.OriginalWheelNativeDomain.supplied then
      for required in [``FourColor.OriginalWheelNativeDomain.minimum,
        ``FourColor.CoreWheelFacialParity.total_odd,
        ``FourColor.NativeFacialNormalization.normalize,
        ``FourColor.OriginalWheelNativeSphere.geometry,
        ``FourColor.OriginalWheelNativeSphere.strict_darts] do
        unless seen.contains required do
          throwError m!"Missing original-source continuation domain: {required}"
    if root == ``FourColor.OriginalWheelNativeDomain.reconstruct then
      for required in [``FourColor.OriginalWheelFacialEntry.reconstruct,
        ``FourColor.JointWheelReconstruction.reconstruct,
        ``FourColor.JointWheelReconstruction.reconstruct_unchanged] do
        unless seen.contains required do
          throwError m!"Missing complete shared source colouring: {required}"
    if root == ``FourColor.NativeTwelveOddReduction.supplied then
      for required in [``FourColor.NativeTwelveOddSupply.high_core_pressure,
        ``FourColor.NativeJointEarSupply.triple_packing,
        ``FourColor.NativeThreeFringeSupply.curvature_balance,
        ``FourColor.NativeTwoEarDeletion.sphere,
        ``FourColor.NativeTwoEarDeletion.dart_count,
        ``FourColor.NativeTwoEarDeletion.reconstruct,
        ``FourColor.NativeTwoEarDeletion.odd_budget,
        ``FourColor.NativeTwoEarDeletion.minimum_three,
        ``FourColor.NativePaidThreeReduction.paid_budget,
        ``FourColor.NativePaidThreeReduction.reduction,
        ``FourColor.NativeCoreThreeStar.minimum_two] do
        unless seen.contains required do
          throwError m!"Missing supplied high-core operation: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Native twelve-odd continuation: {roots.length} roots; \
    {all.toList.length} declarations. Standard axioms only. Original \
    five/six sources above seventy-two vertices supply minimum-three \
    native geometry and the total twelve-odd budget, or are independently \
    coloured. In the no-four branch, core degree at least nineteen \
    supplies an actual paid or joint deletion with strict dart descent, \
    retained resource and complete reconstruction. Joint deletion retains \
    minimum degree three. Small-core cases, blocked folds and universal \
    terminal coverage remain open."
