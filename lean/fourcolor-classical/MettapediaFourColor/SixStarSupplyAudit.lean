import MettapediaFourColor.ReferenceSixStarSupply
import Lean.Util.CollectAxioms

/-!
# Dependency audit for geometric supply and its reference consumer

The general supply is derived from actual Euler and dart counts. The
native bound must consume this same counting law and the existing planar
wheel reconstruction with actual strict dart descent. No configuration
certificate or complete Four Colour theorem may occur in these proofs.
-/

open Lean Elab Command
open Mettapedia.GraphTheory.FourColor GoertzelV24FaceOrbitIncidence

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.SixStarCounting.cover,
    ``FourColor.SixStarCounting.card_le_defect_budget,
    ``FourColor.SixStarCounting.exists_of_budget_lt,
    ``FourColor.SixStarCounting.budget_of_five_six,
    ``FourColor.SphericalSixStarSupply.curvature,
    ``FourColor.SphericalSixStarSupply.defects_twelve_of_curvature,
    ``FourColor.SphericalSixStarSupply.defects_twelve,
    ``FourColor.SphericalSixStarSupply.supply_of_twelve,
    ``FourColor.SphericalSixStarSupply.small_or_star,
    ``FourColor.ReferenceSixStarSupply.degree_eq_face_darts,
    ``FourColor.ReferenceSixStarSupply.degree_eq_face_boundary,
    ``FourColor.ReferenceSixStarSupply.curvature,
    ``FourColor.ReferenceSixStarSupply.defects_twelve,
    ``FourColor.ReferenceSixStarSupply.no_all_six_star,
    ``FourColor.ReferenceSixStarSupply.card_le_defect_budget,
    ``FourColor.ReferenceSixStarSupply.at_most_seventy_two,
    ``FourColor.ReferenceSixStarSupply.native_degrees_of_arities,
    ``FourColor.ReferenceSixStarSupply.at_most_seventy_two_of_arities]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.Bulk,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.WheelComplete,
    `FourColor.P2Replay62, `FourColor.DiamondProfileData,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `FourColor.check_reducible_valid, `FourColor.check_reducible_valid_num,
    `FourColor.check_reducible_valid_at, `FourColor.reducible_all]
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
    if root == ``FourColor.SphericalSixStarSupply.curvature then
      for needed in [``SimpleGraph.dart_card_eq_sum_degrees,
          ``RotationSystem.card_darts_eq_twice_card_edges,
          ``sum_card_orbitFaceDarts_eq_card_darts] do
        unless seen.contains needed do
          throwError m!"Missing actual Euler-count argument: {needed}"
    if root == ``FourColor.ReferenceSixStarSupply.at_most_seventy_two ||
        root == ``FourColor.ReferenceSixStarSupply.at_most_seventy_two_of_arities then
      for needed in [``FourColor.SixStarCounting.exists_of_budget_lt,
          ``FourColor.SixStarCounting.cover,
          ``FourColor.SphericalSixStarSupply.defects_twelve_of_curvature,
          ``FourColor.ReferenceSixStarSupply.degree_eq_face_darts,
          ``FourColor.ReferenceEvenWheelExclusion.exclude,
          ``FourColor.EvenWheelCarrierRepair.reconstruct,
          ``FourColor.EvenWheelListRepair.repair,
          ``FourColor.EvenWheelCarrierPlanar.planar_and_faithful,
          ``FourColor.EvenWheelDartCarrier.strict_darts] do
        unless seen.contains needed do
          throwError m!"Missing supply, joint reconstruction or strict native descent: {needed}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Six-star supply and native seventy-two-vertex residual: {roots.length} roots; \
    {all.toList.length} declarations. No original repair certificate or complete theorem. \
    Standard axioms only."
