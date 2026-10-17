import Mettapedia.GraphTheory.FourColor.L0NativeMinimumFaceCycles
import Mettapedia.GraphTheory.FourColor.L0NativeCyclicShoreAudit
import Lean.Util.CollectAxioms

/-! Audit exact induced-shore vertex/dart transport, bridge-free paths
and both independently supplied native minimum facial-cycle consumers.
No all-cut-port boundary or inward peeling theorem is assumed. -/

open Lean Elab Command
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let roots : List (Name × List Name) := [
    (``InducedShoreRotation.dartEquiv,[]),
    (``InducedShoreRotation.dart_edge_ambient,[]),
    (``InducedShoreRotation.touched_iff,[]),
    (``InducedShoreRotation.vertexEquiv,[``InducedShoreRotation.touched_iff]),
    (``InducedShoreRotation.inducedData,[``InducedShoreRotation.dartEquiv]),
    (``InducedShoreRotation.dart_alpha,[]),
    (``InducedShoreRotation.dart_rho,[]),
    (``InducedShoreRotation.primalIso,[``RotationSystemExactTransport.primalIso]),
    (``InducedShoreRotation.shore_connected,[]),
    (``InducedShoreRotation.bridge_free,[``RotationSystemExactTransport.bridgeFree]),
    (``InducedShoreRotation.no_isolated_of_connected_cycle,[]),
    (``InducedShoreRotation.exists_outer_of_cycle,[]),
    (``InducedShoreRotation.induced_two_sided,[``InducedShoreRotation.bridge_free,``InducedShoreRotation.no_isolated_of_connected_cycle,``SubcubicShoreBoundary.two_sided,``RotationSystemExactTransport.twoSided]),
    (``InducedShoreRotation.rooted_cycle,[``InducedShoreRotation.induced_two_sided,``exists_rootedFaceCycle_of_degree_le_three]),
    (``L0NativeMinimumFaceCycles.minimum_face_cycles,[``L0NativeCyclicShoreGeometry.minimum_bridge_free_shores,``InducedShoreRotation.exists_outer_of_cycle,``InducedShoreRotation.rooted_cycle,``RotationSystemExactTransport.mapClass])]
  let allowed : List Name := [``propext,``Classical.choice,``Quot.sound]
  let forbidden : List Name := [
    `Mettapedia.GraphTheory.FourColor.GoertzelV24TwoEdgeCutMinimality.GraphBackedVertexMinimalTaitCounterexample,
    `sorryAx,
    `Lean.ofReduceBool,
    `FourColor,
    `MettapediaFourColor,
    `Mettapedia.GraphTheory.Basic,
    `Mettapedia.GraphTheory.FourColor.SourceReconstructionClassical,
    `Mettapedia.GraphTheory.FourColor.WheelRepairData,
    `Mettapedia.GraphTheory.FourColor.ExceptionalRepairData,
    `Mettapedia.GraphTheory.FourColor.L0SignedCountObstruction]
  let mut all : NameSet := {}
  for (root,required) in roots do
    let mut seen : NameSet := {}
    let mut todo := [root]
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
    for name in required do
      unless seen.contains name do
        throwError m!"Missing load-bearing dependency in {root}: {name}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
  logInfo m!"Native induced-shore cycles: {roots.length} roots; \
    {all.toList.length} declarations; standard axioms only. The actual \
    vertex and dart equivalences preserve reversal, first-return rotation \
    and original edge labels. Independent native minimum geometry supplies \
    both connected bridge-free induced shores and nonempty cycle carriers. \
    Their canonical facial cycles retain ordered darts and full edge support. \
    No complete Four Colour theorem, noncolourable minimality, cyclic-five \
    premise or large legacy table supplies this result. All-cut-port outer \
    boundary identification, inward peeling and general L0 selection remain open."
