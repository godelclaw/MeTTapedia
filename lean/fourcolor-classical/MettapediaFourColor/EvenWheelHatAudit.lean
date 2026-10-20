import MettapediaFourColor.EvenWheelHatConsumers
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.InducedFiveCycleCrossings.missing_at_vertex,
    ``FourColor.InducedFiveCycleCrossings.crossing_eq_of_incident,
    ``FourColor.InducedFiveCycleShore.removed_card,
    ``FourColor.InducedFiveCycleShore.removed_matching,
    ``FourColor.InducedFiveCycleShore.five_le_side,
    ``FourColor.InducedFiveCycleShore.exists_small_shore,
    ``FourColor.InducedFiveCycleShore.pure_face_count,
    ``FourColor.InducedFiveCycleFilling.pure_face_geometry,
    ``FourColor.InducedFiveCycleFilling.pure_edge_endpoints,
    ``FourColor.InducedFiveCycleFilling.dual_degree,
    ``FourColor.InducedFiveCycleFilling.common_neighbor,
    ``FourColor.WheelHatReading.hat_injective,
    ``FourColor.WheelHatReading.petal_hat_iff,
    ``FourColor.EvenWheelIndependentHats.shared_petal_not_five,
    ``FourColor.EvenWheelIndependentHats.independent,
    ``FourColor.EvenWheelIndependentHats.retained_independent,
    ``FourColor.EvenWheelHatConsumers.Six.independent,
    ``FourColor.EvenWheelHatConsumers.Eight.independent]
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
    if root == ``FourColor.EvenWheelHatConsumers.Six.independent ||
        root == ``FourColor.EvenWheelHatConsumers.Eight.independent then
      for needed in [``FourColor.EvenWheelIndependentHats.independent,
          ``FourColor.InducedFiveCycleFilling.common_neighbor,
          ``FourColor.InducedFiveCycleCrossings.crossing_eq_of_incident,
          ``FourColor.InducedFiveCycleShore.exists_small_shore,
          ``FourColor.InducedFiveCycleShore.pure_face_count] do
        unless seen.contains needed do
          throwError m!"Missing shared native geometry in {root}: {needed}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Native five-cycle filling and wheel hats: {roots.length} roots; \
    {all.toList.length} declarations."
