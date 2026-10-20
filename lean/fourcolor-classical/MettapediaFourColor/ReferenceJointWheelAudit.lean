import MettapediaFourColor.ReferenceJointWheelExclusion
import Lean.Util.CollectAxioms

/-!
# Audit of actual reference consumption of the joint operation

Minimality is admitted at this final consumer. The proof must use the
constructive batch operation, supplied occurrences, shared witness and
strict actual dart descent. Earlier single-star exclusions and completed
Four Colour proofs are excluded from this dependency path.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.ReferenceJointWheelExclusion.geometry,
    ``FourColor.ReferenceJointWheelExclusion.sphere,
    ``FourColor.ReferenceJointWheelExclusion.exclude,
    ``FourColor.ReferenceJointWheelExclusion.at_most_seventy_two]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.Bulk,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.WheelComplete,
    `FourColor.P2Replay62, `FourColor.DiamondProfileData,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `FourColor.check_reducible_valid, `FourColor.reducible_all,
    `FourColor.ReferenceEvenWheelExclusion.exclude,
    `FourColor.EvenWheelCarrierRepair,
    `FourColor.ReferenceSixStarSupply.no_all_six_star,
    `FourColor.ReferenceSixStarSupply.at_most_seventy_two,
    `FourColor.ReferenceSixStarSupply.at_most_seventy_two_of_arities,
    `FourColor.ReferenceCurvatureLocalization]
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
          throwError m!"Forbidden final-consumer dependency in {root}: {name}"
        if let some info := env.find? name then
          todo := info.getUsedConstantsAsSet.toList ++ todo
    if root == ``FourColor.ReferenceJointWheelExclusion.exclude ||
        root == ``FourColor.ReferenceJointWheelExclusion.at_most_seventy_two then
      for needed in [``FourColor.JointWheelCarrierRepair.reconstruct,
          ``FourColor.JointWheelCarrierRepair.smaller_admissible,
          ``FourColor.JointWheelCarrierPlanar.planar_and_faithful,
          ``FourColor.JointWheelQuotient.strict_darts,
          ``FourColor.EvenWheelListRepair.repair] do
        unless seen.contains needed do
          throwError m!"Missing actual joint reduction input: {needed}"
    if root == ``FourColor.ReferenceJointWheelExclusion.at_most_seventy_two then
      unless seen.contains ``FourColor.JointWheelSupply.supplied do
        throwError "Missing nonvacuous geometric batch supplier"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Reference joint-wheel consumer: {roots.length} roots; \
    {all.toList.length} declarations. \
    Actual batch supplier, complete witness and strict original dart descent. \
    No original certificate, earlier single-star exclusion or complete Four Colour theorem. \
    Standard axioms only."
