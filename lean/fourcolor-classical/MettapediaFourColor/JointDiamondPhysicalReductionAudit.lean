import MettapediaFourColor.JointDiamondLocalExteriorReduction
import Lean.Util.CollectAxioms

/-! Audit specified-input physical reconstruction and the local geometric
consumer. The shared diamond profile is retained. Global normal-form
reduction, independent catalogue rank certificates and complete Four Colour
endpoints are excluded. Geometric occurrence supply remains separate. -/

open Lean Elab Command FourColor Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let roots : List (Name × List Name) := [
    (``JointDiamondPhysicalReconstruction.repair,
      [``PhysicalKempeHistory.reachable_closed, ``DiamondProfileCertificate.repair]),
    (``JointDiamondPhysicalReconstruction.reconstruct_open,
      [``OpenTangleClosedWitness.glueOpen]),
    (``JointDiamondPhysicalReconstruction.every_smaller_input,
      [``DiamondCoupledWiring.Rotation.restrict,
       ``JointDiamondPhysicalReconstruction.reconstruct_open]),
    (``JointDiamondLocalExteriorReduction.small_cut_constant,
      [``SmallCutConnectedBridgeless.no_small_cut_of_connected_bridgeless]),
    (``JointDiamondLocalExteriorReduction.wired_structural,
      [``JointDiamondLocalExteriorReduction.small_cut_constant,
       ``DiamondCoupledWiring.Rotation.structural]),
    (``JointDiamondLocalExteriorReduction.face_decrease,
      [``OpenTanglePortFaceCount.face_count,
       ``DiamondCoupledWiring.Rotation.face_count_opposite]),
    (``JointDiamondLocalExteriorReduction.smaller_class,
      [``JointDiamondLocalExteriorReduction.wired_structural,
       ``JointDiamondLocalExteriorReduction.face_decrease]),
    (``JointDiamondLocalExteriorReduction.strict_reduction,
      [``JointDiamondLocalExteriorReduction.smaller_class,
       ``JointDiamondPhysicalReconstruction.every_smaller_input])]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let forbidden : List Name := [
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly, `FourColor.CompositionalComplete,
    `FourColor.reducible_all, `FourColor.reducible_block_0,
    `FourColor.DiamondSplitRepair.base_001, `FourColor.DiamondSplitRepair.base_002,
    `FourColor.JointDiamondPatch.Tangle.CutLifting,
    `FourColor.JointDiamondPatch.Tangle.Occurrence.wired_class,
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
  logInfo m!"Joint-diamond physical reduction: {roots.length} roots; \
    {inspected.toList.length} declarations; specified smaller input, finite actual \
    exterior history, local class preservation and strict twelve-vertex decrease. \
    Occurrence and guard supply remain separate."
