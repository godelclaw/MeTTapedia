import MettapediaFourColor.NativeFiveSixDual
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.TriangularFaceSeparation.two_sided,
    ``FourColor.TriangularFaceSeparation.opposite_face,
    ``FourColor.TriangularFaceSeparation.no_opposite_consecutive,
    ``FourColor.TriangularFaceSeparation.shared_edge_unique,
    ``FourColor.NativeTriangularDual.shared_unique,
    ``FourColor.NativeTriangularDual.data,
    ``FourColor.NativeTriangularDual.face_step,
    ``FourColor.NativeTriangularDual.native_two_sided,
    ``FourColor.NativeTriangularDual.face_count,
    ``FourColor.NativeTriangularDual.connected,
    ``FourColor.NativeTriangularDual.native_geometry,
    ``FourColor.NativeTriangularDual.graph_geometry,
    ``FourColor.NativeTriangularDual.face_period,
    ``FourColor.NativeTriangularDual.graph_face_period,
    ``FourColor.SimpleCycleSupport.other_incident,
    ``FourColor.SimpleCycleSupport.three_le_of_flow,
    ``FourColor.SimpleCycleSupport.three_le_of_cycleSpace,
    ``FourColor.NativeDualCyclicThree.active_iff,
    ``FourColor.NativeDualCyclicThree.support_card,
    ``FourColor.NativeDualCyclicThree.cyclic_three,
    ``FourColor.NativeCubicMinimumShore.connected,
    ``FourColor.NativeCubicMinimumShore.regular,
    ``FourColor.NativeCubicMinimumShore.incident_degree,
    ``FourColor.NativeCubicMinimumShore.shore_paths,
    ``FourColor.NativeCubicMinimumShore.patches,
    ``FourColor.NativeCubicCyclicFive.no_small_cut,
    ``FourColor.NativeCubicCyclicFive.cyclic_five,
    ``FourColor.NativeCubicCyclicFive.of_three_connected,
    ``FourColor.NativeFiveSixDual.low,
    ``FourColor.NativeFiveSixDual.periods,
    ``FourColor.NativeFiveSixDual.cyclic_five]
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
    `Mettapedia.GraphTheory.FourColor.GoertzelV24TwoEdgeCutMinimality.GraphBackedVertexMinimalTaitCounterexample,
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
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Original five/six dual geometry: {roots.length} roots; \
    {all.toList.length} declarations. Standard axioms only; no colouring, \
    configuration repair, discharging or counterexample-minimality dependency."
