import MettapediaFourColor.NativeReversedFiveInterface
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.BoundaryCycleNeighbours.neighbour_stays,
    ``FourColor.BoundaryCycleNeighbours.port_degree_two,
    ``FourColor.BoundaryCycleNeighbours.inward_target_boundary,
    ``FourColor.BoundaryCycleNeighbours.inward_target_ne_port,
    ``FourColor.BoundaryCycleNeighbours.port_neighbour_not_interior,
    ``FourColor.InwardPortRoles.target_boundary,
    ``FourColor.InwardPortRoles.target_ne_port,
    ``FourColor.InwardPortRoles.target_injective,
    ``FourColor.InwardPortRoles.boundary_partition,
    ``FourColor.InducedRotationStep.ambient_injective,
    ``FourColor.InducedRotationStep.rho_step,
    ``FourColor.InducedRotationStep.phi_step,
    ``FourColor.BoundaryRotationCorners.predecessor_mem,
    ``FourColor.BoundaryRotationCorners.predecessor_end,
    ``FourColor.BoundaryRotationCorners.successor_mem,
    ``FourColor.BoundaryRotationCorners.no_backtrack,
    ``FourColor.BoundaryRotationCorners.old_port_turn,
    ``FourColor.BoundaryRotationCorners.old_full_turn,
    ``FourColor.ReversedBoundaryLocal.third_corner,
    ``FourColor.ReversedBoundaryLocal.old_port,
    ``FourColor.ReversedBoundaryLocal.new_port,
    ``FourColor.ReversedBoundaryLocal.propagate,
    ``FourColor.ReversedBoundaryOrbit.all,
    ``FourColor.NativeInwardPortSupply.supply,
    ``FourColor.NativeInwardPortSupply.seed,
    ``FourColor.ReversedBoundaryExact.step,
    ``FourColor.ReversedBoundaryExact.exhaustive,
    ``FourColor.ReversedBoundaryExact.length_eq,
    ``FourColor.NativeReversedFiveInterface.circuit,
    ``FourColor.NativeReversedFiveInterface.ordered_circuit,
    ``FourColor.NativeReversedFiveInterface.unfilled_source]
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
    `FourColor.InducedFiveCycleFilling, `FourColor.InducedFiveCycleShore,
    `FourColor.InducedFiveCycleCrossings,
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
    if root == ``FourColor.NativeReversedFiveInterface.ordered_circuit then
      for required in [``FourColor.ExactFivePeeling.inward,
        ``FourColor.ExactFiveMatching.matching,
        ``FourColor.InwardPortRoles.boundary_partition,
        ``FourColor.BoundaryRotationCorners.old_port_turn,
        ``FourColor.BoundaryRotationCorners.old_full_turn,
        ``FourColor.NativeInwardPortSupply.supply,
        ``FourColor.NativeInwardPortSupply.seed,
        ``FourColor.ReversedBoundaryOrbit.all,
        ``FourColor.ReversedBoundaryExact.step,
        ``FourColor.ReversedBoundaryExact.exhaustive,
        ``FourColor.ReversedBoundaryExact.length_eq,
        ``Mettapedia.GraphTheory.FourColor.L0NativeMinimumPerimeter.BoundaryCycle.portFace] do
        unless seen.contains required do
          throwError m!"Missing actual reversed-interface dependency: {required}"
    if root == ``FourColor.NativeReversedFiveInterface.unfilled_source then
      for required in [``FourColor.NativeFiveShoreFilling.unfilled_large_shores,
        ``FourColor.ExactFivePeeling.ten_geometry,
        ``FourColor.NativeReversedFiveInterface.ordered_circuit] do
        unless seen.contains required do
          throwError m!"Missing original-source consumer dependency: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Native reversed five-cut interface: {roots.length} roots; \
    {all.toList.length} declarations. Standard axioms only. Source geometry \
    supplies the complete reversed ten-cycle and its exact step order. \
    Whole-source cylinder recognition and colouring reduction remain open."
