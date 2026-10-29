import MettapediaFourColor.FanConstantFourthNative
import Lean.Util.CollectAxioms

open Lean Elab Command FourColor

run_cmd do
  let env ← getEnv
  let contracts : List (Name × List Name) := [
    (``FanHatTransitionRepair.path, []),
    (``FanHatTransitionRepair.left_hat, []),
    (``FanHatTransitionRepair.right_hat, []),
    (``FanHatTransitionRepair.exists_transition, []),
    (``FanHatTransitionRepair.reconstruct,
      [``FanHatTransitionRepair.path, ``PairedFanReconstruction.fill_general]),
    (``FanHatTransitionRepair.exterior, []),
    (``FanConstantFourthRepair.repair,
      [``FacialComponentBoundary.Collar.complementary,
        ``SimpleGraph.Coloring.swapOnKempeComponent,
        ``FanHatTransitionRepair.exists_transition,
        ``FanHatTransitionRepair.reconstruct,
        ``PairedFanReconstruction.reconstruct_iff]),
    (``FanReconstructionNative.Nine.planar, []),
    (``FanReconstructionNative.Eleven.planar, []),
    (``FanConstantFourthNative.Nine.planar, []),
    (``FanConstantFourthNative.Nine.collar, []),
    (``FanConstantFourthNative.Nine.consumer,
      [``FanConstantFourthRepair.repair, ``FanConstantFourthNative.Nine.collar,
        ``FanConstantFourthNative.Nine.planar, ``FanReconstructionNative.Nine.iso]),
    (``FanConstantFourthNative.Eleven.planar, []),
    (``FanConstantFourthNative.Eleven.collar, []),
    (``FanConstantFourthNative.Eleven.consumer,
      [``FanConstantFourthRepair.repair, ``FanConstantFourthNative.Eleven.collar,
        ``FanConstantFourthNative.Eleven.planar, ``FanReconstructionNative.Eleven.iso])]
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
  logInfo m!"One-switch constant-fourth repair: {contracts.length} roots; \
    {all.toList.length} declarations; actual component histories, geometric \
    separation, complete exterior witnesses, zero original certificates, standard axioms."
