import MettapediaFourColor.FanSevenOriginalConsumers
import MettapediaFourColor.FanSevenHatIndependence
import Lean.Util.CollectAxioms

open Lean Elab Command FourColor

run_cmd do
  let env ← getEnv
  let contracts : List (Name × List Name) := [
    (``FanSevenNativeSeparation.rim_injective, []),
    (``FanSevenNativeSeparation.drop_strict, []),
    (``FanSevenNativeSeparation.missing, []),
    (``FanSevenNativeSeparation.arm_options, []),
    (``FanSevenNativeSeparation.arm, [``FanSevenNativeSeparation.arm_options]),
    (``FanSevenNativeSeparation.augment, [``FanSevenNativeSeparation.arm]),
    (``FanSevenNativeSeparation.separation,
      [``FanSevenNativeSeparation.augment, ``FanSevenNativeSeparation.missing,
        ``FacialComponentBoundary.Collar.paths, ``FacialComponentBoundary.component_walk]),
    (``FanSevenNativeRepair.repair,
      [``FanSevenNativeSeparation.separation, ``FanSevenSourceRepair.repair_of_separation,
        ``FanAllMiddleRepair.repair_of_separation, ``FanMixedPairRepair.repair_of_separation,
        ``FanReflectedMixedRepair.repair_of_separation,
        ``FanConstantFourthRepair.repair_of_separation, ``KempePaletteTransport.history]),
    (``FanSevenOriginalConsumers.rows, []),
    (``FanSevenOriginalConsumers.cyclic, []),
    (``FanSevenOriginalConsumers.connected, []),
    (``FanSevenOriginalConsumers.triangular, []),
    (``FanSevenOriginalConsumers.planar, [``FanSevenOriginalConsumers.triangular]),
    (``FanSevenOriginalConsumers.hub_turns, []),
    (``FanSevenOriginalConsumers.consumer,
      [``FanSevenNativeRepair.repair, ``FanSevenOriginalConsumers.planar,
        ``FanSevenOriginalConsumers.hub_turns, ``FanMixedPairNative.iso]),
    (``FanSevenHatIndependence.independent_of_disjoint_ends,
      [``InducedFiveCycleFilling.common_neighbor, ``WheelHatReading.petal_hat_iff]),
    (``FanSevenHatIndependence.selected_independent,
      [``FanSevenHatIndependence.independent_of_disjoint_ends]),
    (``FanMixedPairNative.third_minimum_five, [])]
  let forbidden := [`sorryAx, `Lean.ofReduceBool,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.WheelComplete, `FourColor.SkeletonComplete,
    `FourColor.FanMajorityBranch.repair,
    `FourColor.FanMajorityBranch.colourable_of_observation,
    `FourColor.FanMajorityBranch.colourable_of_planar_disk,
    `FourColor.FanSingleHatRepair.reconstruct,
    `FourColor.FanReconstructionNative.Nine.majority_consumer,
    `FourColor.FanReconstructionNative.Eleven.majority_consumer,
    `FourColor.FanReconstructionNative.Nine.modelFull,
    `FourColor.FanReconstructionNative.Eleven.modelFull,
    `FourColor.reducible_all,
    `FourColor.reducibility, `FourColor.coversRec,
    `FourColor.DiamondProfileData, `FourColor.WheelRepairData,
    `FourColor.ExceptionalRepairData, `FourColor.WheelSeedRepairData]
  let forbidden := forbidden ++ [
    ``KempeBoundaryOrder.of_collar,
    ``FanAllMiddleRepair.repair, ``FanMixedPairRepair.repair,
    ``FanReflectedMixedRepair.repair, ``FanConstantFourthRepair.repair,
    ``FanSevenSourceRepair.repair, ``FanSevenSourceRepair.normalized,
    `FourColor.FanSevenSourceNative, `FourColor.FanConstantFourthNative,
    ``FanMixedPairNative.collar, ``FanMixedPairNative.coneStars,
    ``FanMixedPairNative.coneRows, ``FanMixedPairNative.coneRotation,
    ``FanMixedPairNative.cone_cyclic, ``FanMixedPairNative.cone_connected,
    ``FanMixedPairNative.cone_triangular, ``FanMixedPairNative.cone_planar]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut all : NameSet := {}
  for (root, required) in contracts do
    let mut todo := [root]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let name := todo.head!
      todo := todo.tail!
      if !seen.contains name then
        seen := seen.insert name
        all := all.insert name
        let certificate := match name with
          | .str stem "reducible" => stem.toString.startsWith "FourColor.Bulk.Cfg" ||
              stem.toString.startsWith "FourColor.Bulk.Hyb"
          | _ => false
        if certificate || forbidden.any (·.isPrefixOf name) then
          throwError m!"Forbidden dependency in {root}: {name}"
        if let some info := env.find? name then
          todo := info.getUsedConstantsAsSet.toList ++ todo
    for name in required do
      unless seen.contains name do
        throwError m!"Missing load-bearing dependency in {root}: {name}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Original-rotation fan source repair: {contracts.length} roots; \
    {all.toList.length} declarations; actual native hub geometry and component \
    histories, whole exterior fields, zero cone dependencies, zero original \
    certificates, standard axioms."
