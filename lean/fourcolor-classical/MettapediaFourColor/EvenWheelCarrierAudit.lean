import MettapediaFourColor.EvenWheelCarrierConsumers
import MettapediaFourColor.EulerFaithfulQuotient
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.QuotientExteriorOrbits.kept,
    ``FourColor.QuotientExteriorOrbits.rotate_node,
    ``FourColor.QuotientExteriorOrbits.same_node,
    ``FourColor.QuotientExteriorOrbits.component_at_vertex,
    ``FourColor.QuotientExteriorOrbits.connected,
    ``FourColor.EvenWheelCarrierConnected.outside_fibre,
    ``FourColor.EvenWheelCarrierConnected.label_surjective,
    ``FourColor.EvenWheelCarrierConnected.connected,
    ``FourColor.TriangleRestrictionFaceCount.permutation_eq_first_return,
    ``FourColor.TriangleRestrictionFaceCount.cycle_count_balance,
    ``FourColor.EvenWheelCarrierConnected.face_count_balance,
    ``FourColor.EvenWheelCarrierConsumers.six,
    ``FourColor.EvenWheelCarrierConsumers.eight,
    ``FourColor.EulerFaithfulQuotient.planar_and_faithful_of_lower]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.Bulk,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.P2Replay62,
    `FourColor.DiamondProfileData, `FourColor.WheelRepairData,
    `FourColor.ExceptionalRepairData, `FourColor.check_reducible_valid,
    `FourColor.check_reducible_valid_num, `FourColor.check_reducible_valid_at]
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
    if root == ``FourColor.EvenWheelCarrierConsumers.six ||
        root == ``FourColor.EvenWheelCarrierConsumers.eight then
      for needed in [``FourColor.QuotientExteriorOrbits.connected,
          ``FourColor.QuotientExteriorOrbits.same_node,
          ``FourColor.EvenWheelCarrierConnected.outside_fibre,
          ``FourColor.EvenWheelCarrierConnected.label_surjective,
          ``FourColor.EvenWheelExteriorConnected.connected,
          ``FourColor.EvenWheelHatPaths.free_reachable,
          ``FourColor.EvenWheelNativeRepair.paired_free] do
        unless seen.contains needed do
          throwError m!"Missing shared native geometry in {root}: {needed}"
    if root == ``FourColor.EulerFaithfulQuotient.planar_and_faithful_of_lower then
      for needed in [``FourColor.Hypermap.eulerRhs_le_eulerLhs,
          ``FourColor.Hypermap.Plain.card_eq,
          ``FourColor.EulerFaithfulQuotient.nodeLabel_surjective] do
        unless seen.contains needed do
          throwError m!"Missing Euler argument: {needed}"
    if root == ``FourColor.EvenWheelCarrierConnected.face_count_balance then
      for needed in [``FourColor.TriangleRestrictionFaceCount.permutation_eq_first_return,
          ``Mettapedia.GraphTheory.FourColor.GoertzelV24RetainedSpliceFaceCount.hitOrbitEquivNextHitOrbit,
          ``Mettapedia.GraphTheory.FourColor.GoertzelV24RetainedSpliceFaceCount.card_permOrbit_eq_hit_add_nonHit] do
        unless seen.contains needed do
          throwError m!"Missing first-return face argument: {needed}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Connected wheel carrier and label occurrence: {roots.length} roots; \
    {all.toList.length} declarations."
