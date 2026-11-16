import MettapediaFourColor.PortBoundaryOrder
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.PatchBoundarySaturation.inwardPortEquiv,
    ``FourColor.PatchBoundarySaturation.boundary_edges_eq,
    ``FourColor.PatchBoundarySaturation.edges_exhausted,
    ``FourColor.FiveCutLayerBoundary.ten_boundary_edges,
    ``FourColor.FiveCutLayerBoundary.no_hidden_boundary_edges,
    ``FourColor.PortBoundaryOrder.after_port_inside,
    ``FourColor.PortBoundaryOrder.after_port_mem,
    ``FourColor.PortBoundaryOrder.port_successor,
    ``FourColor.PortBoundaryOrder.port_direction,
    ``FourColor.NativeFivePortOrder.successor,
    ``FourColor.NativeFivePortOrder.direction]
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
    if root == ``FourColor.FiveCutLayerBoundary.no_hidden_boundary_edges then
      for required in [``FourColor.ExactFivePeeling.inward,
        ``FourColor.PatchBoundarySaturation.inwardPortEquiv,
        ``FourColor.PatchBoundarySaturation.boundary_edges_eq,
        ``FourColor.PatchBoundarySaturation.edges_exhausted] do
        unless seen.contains required do
          throwError m!"Missing actual edge-exhaustion dependency: {required}"
    if root == ``FourColor.NativeFivePortOrder.direction then
      for required in [``FourColor.ExactFiveMatching.matching,
        ``FourColor.PortBoundaryOrder.after_port_mem,
        ``Mettapedia.GraphTheory.FourColor.L0NativeMinimumPerimeter.BoundaryCycle.portFace] do
        unless seen.contains required do
          throwError m!"Missing actual port-direction dependency: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Native five-cut boundary rigidity: {roots.length} roots; \
    {all.toList.length} declarations. Standard axioms only. The actual boundary \
    has no hidden edges and its directions at ports follow the original rotation. \
    Full reversed-interface and cylinder reconstruction remain open."
