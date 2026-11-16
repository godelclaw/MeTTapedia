import MettapediaFourColor.OriginalWheelSupply
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.NativeSphericalCycleCut.support_card,
    ``FourColor.NativeSphericalCycleCut.crosses_edge,
    ``FourColor.NativeSphericalCycleCut.support_map,
    ``FourColor.NativeSphericalCycleCut.exists_cut,
    ``FourColor.CyclicSmallShore.one_side_small,
    ``FourColor.CyclicSmallShore.triangle,
    ``FourColor.CyclicSmallShore.four,
    ``FourColor.CyclicSmallShore.two_side_adjacent,
    ``FourColor.NativeTriangleFace.boundary_iff,
    ``FourColor.NativeTriangleFace.singleton_face,
    ``FourColor.NativeTriangleFace.three_cycle_face,
    ``FourColor.NativeFaceCorners.edge_injective,
    ``FourColor.NativeFaceCorners.source_member,
    ``FourColor.NativeFaceCorners.edge_vertex_member,
    ``FourColor.NativeFaceCorners.corner,
    ``FourColor.NativeFaceCorners.triangle_facial,
    ``FourColor.NativeFourCycleChord.two_face_patch,
    ``FourColor.NativeFourCycleChord.four_cycle_chord,
    ``FourColor.OriginalWheelSupply.geometry,
    ``FourColor.OriginalWheelSupply.supplied,
    ``FourColor.OriginalWheelSupply.strict_reduction]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.Bulk,
    `FourColor.Present, `FourColor.Configurations,
    `FourColor.theConfig, `FourColor.theRedpart, `FourColor.Discharge,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.TriangleChainComplete,
    `FourColor.P2Replay62, `FourColor.WheelComplete,
    `FourColor.DiamondProfileData, `FourColor.WheelRepairData,
    `FourColor.ExceptionalRepairData, `FourColor.check_reducible_valid,
    `FourColor.check_reducible_valid_num, `FourColor.check_reducible_valid_at,
    `FourColor.Hypermap.MinimalCounterExample, `FourColor.MinimalExceptionalEmbedding,
    `FourColor.ReferenceEvenWheelExclusion, `FourColor.ReferenceSixStarSupply,
    (Name.str `Mettapedia.GraphTheory.FourColor.GoertzelV24TwoEdgeCutMinimality
      "GraphBackedVertexMinimalTaitCounterexample"),
    `Mettapedia.GraphTheory.FourColor.L0TwoFaceMinimumRepair,
    `Mettapedia.GraphTheory.FourColor.L0NativeTwoFaceRepair]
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
    if root == ``FourColor.OriginalWheelSupply.strict_reduction then
      for required in [``FourColor.NativeFaceCorners.triangle_facial,
        ``FourColor.NativeFourCycleChord.four_cycle_chord,
        ``FourColor.JointWheelSupply.supplied,
        ``FourColor.JointWheelCarrierRepair.smaller_admissible,
        ``FourColor.JointWheelCarrierRepair.reconstruct] do
        unless seen.contains required do
          throwError m!"Missing constructive consumer dependency: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Original short-cycle supply: {roots.length} roots; \
    {all.toList.length} declarations. Standard axioms only. Induced-five \
    filling remains an explicit geometric hypothesis, not a proved universal law."
