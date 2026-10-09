import MettapediaFourColor.BranchedCornerSourceRepair
import Lean.Util.CollectAxioms

/-! Audit specified-input physical reconstruction on the original map.
Boundary geometry, restriction and exact reassembly are required dependencies. -/

open Lean Elab Command FourColor
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let roots : List (Name × List Name) := [
    (``BranchedCornerSourceRepair.exterior_cycle,
      [``MixedDiamondPatch.Tangle.FaceRecognition.exterior_order,
       ``BranchedCornerRecognition.iso]),
    (``BranchedCornerSourceRepair.physical_noncrossing,
      [``BranchedCornerSourceRepair.exterior_cycle,
       ``PhysicalKempeBoundaryGeometry.orderedMate_noncrossing,
       ``MixedDiamondPatch.Tangle.FaceRecognition.inside_connected]),
    (``BranchedCornerSourceRepair.reconstruct_source,
      [``BranchedCornerPhysicalRepair.reconstruct_open,
       ``OpenTangleVertexOccurrence.reassemble_colouring]),
    (``BranchedCornerSourceRepair.every_smaller_input,
      [``OpenTangleClosedWitness.restrictOpen,
       ``BranchedCornerSourceRepair.reconstruct_source,
       ``PhysicalKempeHistory.reachable_closed,
       ``DiamondProfileCertificate.repair])]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let forbidden : List Name := [
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly, `FourColor.CompositionalComplete,
    `FourColor.reducible_all, `FourColor.reducible_block_0,
    `FourColor.DiamondSplitRepair.base_001, `FourColor.DiamondSplitRepair.base_002,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `Lean.ofReduceBool, `sorryAx]
  let mut inspected : NameSet := {}
  for (root, required) in roots do
    let mut seen : NameSet := {}
    let mut todo := [root]
    while !todo.isEmpty do
      let name := todo.head!
      todo := todo.tail!
      if !seen.contains name then
        seen := seen.insert name
        inspected := inspected.insert name
        if let some info := env.find? name then
          todo := info.getUsedConstantsAsSet.toList ++ todo
    for name in required do
      unless seen.contains name do
        throwError m!"Required dependency {name} is absent from {root}"
    for name in seen.toList do
      if forbidden.any (·.isPrefixOf name) || name.toString.startsWith "FourColor.Bulk.Cfg" ||
          name.toString.startsWith "FourColor.Bulk.Hyb" then
        throwError m!"Forbidden certificate or complete theorem in {root}: {name}"
    for name in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains name do
        throwError m!"Unexpected axiom in {root}: {name}"
  logInfo m!"Branched original-map repair: {roots.length} roots; \
    {inspected.toList.length} declarations; every smaller input, derived boundary cycle, \
    finite physical history and exact original-map readback."
