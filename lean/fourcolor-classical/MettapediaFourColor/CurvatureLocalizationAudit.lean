import MettapediaFourColor.ReferenceCurvatureLocalization
import Lean.Util.CollectAxioms

/-!
# Dependency audit for curvature-localized wheel supply

The general supply must derive its signed curvature from actual spherical
Euler and dart counts. Native bounds must additionally retain full shared
colouring reconstruction, a planar smaller carrier and actual strict dart
descent through reference minimality. No completed colouring theorem,
original configuration certificate or bulk colouring table is admitted.
-/

open Lean Elab Command
open Mettapedia.GraphTheory.FourColor GoertzelV24FaceOrbitIncidence

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.CurvatureSixStarSupply.highCount_le_negativeCurvature,
    ``FourColor.CurvatureSixStarSupply.curvature_decomposition,
    ``FourColor.CurvatureSixStarSupply.fives_eq_of_curvature,
    ``FourColor.CurvatureSixStarSupply.defects_eq_union,
    ``FourColor.CurvatureSixStarSupply.fives_high_disjoint,
    ``FourColor.CurvatureSixStarSupply.budget_of_minimum_five,
    ``FourColor.CurvatureSixStarSupply.budget_eq_of_curvature,
    ``FourColor.CurvatureSixStarSupply.exact_bound_le_coarse,
    ``FourColor.CurvatureSixStarSupply.supply_of_curvature,
    ``FourColor.CurvatureSixStarSupply.coarse_supply_of_curvature,
    ``FourColor.CurvatureSixStarSupply.fives_eq,
    ``FourColor.CurvatureSixStarSupply.budget_eq,
    ``FourColor.CurvatureSixStarSupply.supply,
    ``FourColor.CurvatureSixStarSupply.coarse_supply,
    ``FourColor.ReferenceCurvatureLocalization.minimum_degree,
    ``FourColor.ReferenceCurvatureLocalization.fives_eq,
    ``FourColor.ReferenceCurvatureLocalization.budget_eq,
    ``FourColor.ReferenceCurvatureLocalization.size_bound,
    ``FourColor.ReferenceCurvatureLocalization.coarse_size_bound,
    ``FourColor.ReferenceCurvatureLocalization.size_bounds,
    ``FourColor.ReferenceCurvatureLocalization.necessary_curvature,
    ``FourColor.ReferenceCurvatureLocalization.necessary_signed_curvature,
    ``FourColor.ReferenceCurvatureLocalization.at_most_seventy_two_of_zero,
    ``FourColor.ReferenceCurvatureLocalization.curvature_of_one_seven,
    ``FourColor.ReferenceCurvatureLocalization.at_most_eighty_six_of_one_seven]
  let nativeConsumers := [``FourColor.ReferenceCurvatureLocalization.size_bound,
    ``FourColor.ReferenceCurvatureLocalization.coarse_size_bound,
    ``FourColor.ReferenceCurvatureLocalization.size_bounds,
    ``FourColor.ReferenceCurvatureLocalization.necessary_curvature,
    ``FourColor.ReferenceCurvatureLocalization.necessary_signed_curvature,
    ``FourColor.ReferenceCurvatureLocalization.at_most_seventy_two_of_zero,
    ``FourColor.ReferenceCurvatureLocalization.at_most_eighty_six_of_one_seven]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.Bulk,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.WheelComplete,
    `FourColor.P2Replay62, `FourColor.P2Conditional,
    `FourColor.DiamondProfileData, `FourColor.WheelRepairData,
    `FourColor.ExceptionalRepairData, `FourColor.check_reducible_valid,
    `FourColor.check_reducible_valid_num, `FourColor.check_reducible_valid_at,
    `FourColor.reducible_all]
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
    if root == ``FourColor.CurvatureSixStarSupply.supply ||
        root == ``FourColor.CurvatureSixStarSupply.coarse_supply then
      for needed in [``FourColor.SphericalSixStarSupply.curvature,
          ``SimpleGraph.dart_card_eq_sum_degrees,
          ``RotationSystem.card_darts_eq_twice_card_edges,
          ``sum_card_orbitFaceDarts_eq_card_darts,
          ``FourColor.CurvatureSixStarSupply.curvature_decomposition,
          ``FourColor.CurvatureSixStarSupply.budget_eq_of_curvature,
          ``FourColor.SixStarCounting.cover] do
        unless seen.contains needed do
          throwError m!"Missing exact Euler or supply dependency: {needed}"
    if nativeConsumers.contains root then
      for needed in [``FourColor.ReferenceCurvatureLocalization.minimum_degree,
          ``FourColor.EvenWheelHatPaths.minimum_degree,
          ``FourColor.ReferenceSixStarSupply.curvature,
          ``FourColor.ReferenceSixStarSupply.degree_eq_face_darts,
          ``FourColor.CurvatureSixStarSupply.curvature_decomposition,
          ``FourColor.CurvatureSixStarSupply.budget_eq_of_curvature,
          ``FourColor.CurvatureSixStarSupply.supply_of_curvature,
          ``FourColor.SixStarCounting.cover,
          ``FourColor.ReferenceEvenWheelExclusion.exclude,
          ``FourColor.EvenWheelCarrierRepair.reconstruct,
          ``FourColor.EvenWheelListRepair.repair,
          ``FourColor.EvenWheelCarrierPlanar.planar_and_faithful,
          ``FourColor.EvenWheelDartCarrier.strict_darts] do
        unless seen.contains needed do
          throwError m!"Missing native geometry, joint reconstruction or descent: {needed}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Curvature-localized wheel supply: {roots.length} roots; \
    {all.toList.length} declarations. No original repair certificate or complete theorem. \
    Standard axioms only."
