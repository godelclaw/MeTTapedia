import MettapediaFourColor.FanReconstructionNative
import Lean.Util.CollectAxioms

open Lean Elab Command FourColor
open Mettapedia.GraphTheory.FourColor.Compositional.CyclicBoundaryMatching

run_cmd do
  let env ← getEnv
  let contracts : List (Name × List Name) := [
    (``FanDominoRepair.reconstruct, []),
    (``FanDominoRepair.forced, []),
    (``FanDominoRepair.reconstruct_iff,
      [``FanDominoRepair.reconstruct, ``FanDominoRepair.forced]),
    (``PairedFanReconstruction.fill_general, []),
    (``PairedFanReconstruction.reconstruct_iff,
      [``FanDominoRepair.reconstruct_iff, ``PairedFanReconstruction.fill_general]),
    (``PairedFanReconstruction.transport, [``PairedFanReconstruction.fill_general]),
    (``PairedFanReconstruction.transport_exterior, []),
    (``FanSingleHatRepair.path, []), (``FanSingleHatRepair.left_hat, []),
    (``FanSingleHatRepair.right_hat, []),
    (``FanSingleHatRepair.reconstruct,
      [``FanSingleHatRepair.path, ``PairedFanReconstruction.fill_general]),
    (``FanMajorityBranch.bumped_direct,
      [``PairedFanReconstruction.reconstruct_iff, ``FanSingleHatRepair.reconstruct]),
    (``FanMajorityBranch.block_card, []),
    (``FanMajorityBranch.repair,
      [``KempeChromogramMatching.majority_coclosure, ``FanMajorityBranch.bumped_direct,
        ``exists_adjacent_majority]),
    (``FanMajorityBranch.colourable_of_observation,
      [``FanMajorityBranch.repair, ``GraphTraceAlignment.align,
        ``PairedFanReconstruction.transport]),
    (``FanMajorityBranch.colourable_of_planar_disk,
      [``PlanarGraphBoundaryClosure.rotation_closed,
        ``FanMajorityBranch.colourable_of_observation]),
    (``FanReconstructionNative.Nine.planar, []),
    (``FanReconstructionNative.Nine.core_degrees, []),
    (``FanReconstructionNative.Nine.iso, []),
    (``FanReconstructionNative.Nine.isolated_component, []),
    (``FanReconstructionNative.Nine.component, []),
    (``FanReconstructionNative.Nine.physical,
      [``SimpleGraph.Coloring.mem_kempeClosure_of_pointwise_swap,
        ``FanReconstructionNative.Nine.component_switch]),
    (``FanReconstructionNative.Nine.no_direct,
      [``PairedFanReconstruction.reconstruct_iff]),
    (``FanReconstructionNative.Nine.colour_exterior,
      [``FanReconstructionNative.Nine.iso]),
    (``FanReconstructionNative.Nine.exterior_planar, [``GraphDiskEuler.planar]),
    (``FanReconstructionNative.Nine.exterior_closed,
      [``PlanarGraphBoundaryClosure.rotation_closed]),
    (``FanReconstructionNative.Nine.majority_native,
      [``FanMajorityBranch.colourable_of_planar_disk,
        ``FanReconstructionNative.Nine.exterior_planar,
        ``FanReconstructionNative.Nine.iso]),
    (``FanReconstructionNative.Eleven.planar, []),
    (``FanReconstructionNative.Eleven.core_degrees, []),
    (``FanReconstructionNative.Eleven.iso, []),
    (``FanReconstructionNative.Eleven.isolated_component, []),
    (``FanReconstructionNative.Eleven.component, []),
    (``FanReconstructionNative.Eleven.physical,
      [``SimpleGraph.Coloring.mem_kempeClosure_of_pointwise_swap,
        ``FanReconstructionNative.Eleven.component_switch]),
    (``FanReconstructionNative.Eleven.no_direct,
      [``PairedFanReconstruction.reconstruct_iff]),
    (``FanReconstructionNative.Eleven.colour_exterior,
      [``FanReconstructionNative.Eleven.iso, ``FanSingleHatRepair.reconstruct]),
    (``FanReconstructionNative.Eleven.exterior_planar, [``GraphDiskEuler.planar]),
    (``FanReconstructionNative.Eleven.exterior_closed,
      [``PlanarGraphBoundaryClosure.rotation_closed]),
    (``FanReconstructionNative.Eleven.majority_native,
      [``FanMajorityBranch.colourable_of_planar_disk,
        ``FanReconstructionNative.Eleven.exterior_planar,
        ``FanReconstructionNative.Eleven.iso])]
  let forbidden := [`sorryAx, `Lean.ofReduceBool,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.WheelComplete, `FourColor.SkeletonComplete,
    `FourColor.reducible_all, `FourColor.reducibility, `FourColor.coversRec,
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
  logInfo m!"Paired-fan reconstruction: {contracts.length} roots; \
    {all.toList.length} declarations; joint witnesses, actual exterior geometry, \
    majority-supplied branch, zero original certificates, standard axioms."
