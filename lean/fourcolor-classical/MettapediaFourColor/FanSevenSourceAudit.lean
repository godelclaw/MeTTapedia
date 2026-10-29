import MettapediaFourColor.FanSevenSourceNative
import Lean.Util.CollectAxioms

open Lean Elab Command FourColor

run_cmd do
  let env ← getEnv
  let contracts : List (Name × List Name) := [
    (``KempeBoundaryOrder.of_collar, [``FacialComponentBoundary.Collar.complementary]),
    (``KempeBoundaryOrder.reflect_order, []),
    (``KempeBoundaryOrder.reflected, [``KempeBoundaryOrder.reflect_order]),
    (``KempeBoundaryOrder.reflected_edges, []),
    (``KempePaletteTransport.pairIso, []),
    (``KempePaletteTransport.membership, []),
    (``KempePaletteTransport.swap_eq, [``KempePaletteTransport.membership]),
    (``KempePaletteTransport.history, [``KempePaletteTransport.swap_eq]),
    (``FanReflectedMixedRepair.iso, [``FanReflectedMixedRepair.attachment_reflected]),
    (``FanReflectedMixedRepair.repair,
      [``FanMixedPairRepair.repair_of_separation, ``KempeBoundaryOrder.reflected,
        ``KempeBoundaryOrder.of_collar, ``FanReflectedMixedRepair.iso]),
    (``FanSevenSourceRepair.normalize, []),
    (``FanSevenSourceRepair.normalized,
      [``FanAllMiddleRepair.repair_of_separation, ``FanMixedPairRepair.repair_of_separation,
        ``FanReflectedMixedRepair.repair_of_separation,
        ``FanConstantFourthRepair.repair_of_separation]),
    (``FanSevenSourceRepair.repair,
      [``FanSevenSourceRepair.normalized_of_separation, ``FanSevenSourceRepair.normalize,
        ``KempePaletteTransport.history, ``PairedFanReconstruction.reconstruct_iff,
        ``FacialComponentBoundary.Collar.complementary]),
    (``FanSevenSourceNative.consumer,
      [``FanSevenSourceRepair.repair, ``FanMixedPairNative.collar,
        ``FanMixedPairNative.cone_planar, ``FanMixedPairNative.iso]),
    (``FanSevenSourceNative.pole_consumer,
      [``FanSevenSourceRepair.repair, ``FanAllMiddleNative.Pole.collar,
        ``FanAllMiddleNative.Pole.cone_planar, ``FanAllMiddleNative.Pole.iso]),
    (``FanSevenSourceNative.mixed_controls, [``FanSevenSourceNative.consumer]),
    (``FanSevenSourceNative.pole_control, [``FanSevenSourceNative.pole_consumer]),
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
  logInfo m!"Complete degree-seven source repair: {contracts.length} roots; \
    {all.toList.length} declarations; actual histories, palette and reflection \
    transport, supplied planar separation, whole exterior witnesses, \
    zero original certificates, standard axioms."
