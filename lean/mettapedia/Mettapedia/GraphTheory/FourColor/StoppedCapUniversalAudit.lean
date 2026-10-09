import Mettapedia.GraphTheory.FourColor.StoppedCapUniversalRepair
import Lean.Util.CollectAxioms

/-! Universal input repair derives a history from low-degree face geometry.
The generic theorem assumes a genuine terminal witness; the fixed consumer
reuses one existing source witness. Earlier supplied repair histories and
complete Four Colour endpoints are absent from every dependency closure.
-/

open Lean Elab Command
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let roots : List (Name × List Name) := [
    (``Mettapedia.GraphTheory.Kempe.OrderedElimination.connected,
      [``SimpleGraph.Coloring.kempeClosure_lifts_vertex_palette]),
    (``Mettapedia.GraphTheory.Kempe.OrderedElimination.forward_connected,
      [``Mettapedia.GraphTheory.Kempe.OrderedElimination.connected,
       ``Mettapedia.GraphTheory.Kempe.OrderedElimination.forward_degree]),
    (``FaceGraphCommands.transposition_derivative, []),
    (``FaceGraphCommands.clique_choice,
      [``SimpleGraph.Coloring.changed_neighbour_of_pointwise_swap]),
    (``FaceGraphCommands.partial_admitted,
      [``FaceGraphCommands.clique_choice, ``FaceGraphCommands.transposition_derivative]),
    (``FaceGraphCommands.history_reach,
      [``FaceGraphCommands.partial_admitted]),
    (``StoppedCapDuals.literal_edge_reading,
      [``StoppedCapDuals.edges_checked, ``StoppedCapDuals.witnesses_checked,
       ``StoppedRowResidualGeometry.Source.faces_checked]),
    (``StoppedCapDuals.kempe_connected,
      [``Mettapedia.GraphTheory.Kempe.OrderedElimination.forward_connected,
       ``StoppedCapDuals.higher_checked]),
    (``StoppedCapDualJoin.connected,
      [``Mettapedia.GraphTheory.Kempe.OrderedElimination.forward_connected,
       ``StoppedCapDuals.higher_checked]),
    (``StoppedCapUniversalRepair.triangle,
      [``StoppedCapDuals.edges_checked, ``StoppedCapDualJoin.inverse_checked]),
    (``StoppedCapUniversalRepair.physical_history,
      [``StoppedCapDualJoin.connected, ``FaceGraphCommands.history_reach,
       ``StoppedCapUniversalRepair.triangle]),
    (``StoppedCapUniversalRepair.input_gradient,
      [``StoppedCapDuals.mapped_faces_checked,
       ``StoppedRowCommandConsumers.Residual228.incidence]),
    (``StoppedCapUniversalRepair.target_gradient, []),
    (``StoppedCapUniversalRepair.smaller_potential,
      [``RotationConservedFacePotential.exists_facePotential,
       ``StoppedRowResidualGeometry.Smaller.euler,
       ``StoppedRowResidualGeometry.Smaller.faces_checked]),
    (``StoppedCapUniversalRepair.repair_to,
      [``StoppedCapUniversalRepair.physical_history,
       ``StoppedCapUniversalRepair.input_gradient,
       ``StoppedCapUniversalRepair.target_gradient,
       ``StoppedCapUniversalRepair.smaller_potential,
       ``StoppedCapUniversalRepair.source_potential,
       ``StoppedRowColourTransport.reach_proper]),
    (``StoppedCapUniversalRepair.every_smaller_colouring,
      [``StoppedCapUniversalRepair.repair_to,
       ``StoppedRowCommandConsumers.Residual228.reconstructed_tait]),
    (``StoppedCapUniversalRepair.literal_reduction,
      [``StoppedCapUniversalRepair.every_smaller_colouring,
       ``StoppedRowResidualGeometry.Source.map_class,
       ``StoppedRowResidualGeometry.Smaller.map_class,
       ``StoppedRowCommandConsumers.Residual228.literal_deletion])]
  let forbidden : List Name := [
    `FourColor, `MettapediaFourColor, `Lean.ofReduceBool,
    `Mettapedia.GraphTheory.FourColor.StoppedRowCommandConsumers.Residual228.smaller_tait,
    `Mettapedia.GraphTheory.FourColor.StoppedRowCommandConsumers.Residual228.smaller_proper,
    `Mettapedia.GraphTheory.FourColor.StoppedRowCommandConsumers.Residual228.stage1,
    `Mettapedia.GraphTheory.FourColor.StoppedRowCommandConsumers.Residual228.stage2,
    `Mettapedia.GraphTheory.FourColor.StoppedRowCommandConsumers.Residual228.repair_result,
    `Mettapedia.GraphTheory.FourColor.StoppedRowCommandConsumers.Residual228.retained_reconstruction]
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
      if forbidden.any (·.isPrefixOf name) then
        throwError m!"Forbidden dependency in {root}: {name}"
      if root != ``StoppedCapUniversalRepair.every_smaller_colouring &&
          root != ``StoppedCapUniversalRepair.literal_reduction &&
          name == ``StoppedRowCommandConsumers.Residual228.reconstructed_tait then
        throwError m!"Generic theorem {root} uses the fixed terminal witness"
    let axioms ← liftCoreM <| collectAxioms root
    for name in axioms do
      unless allowed.contains name do
        throwError m!"Unexpected axiom in {root}: {name}"
    logInfo m!"Audited {root}: {axioms.toList}"
  logInfo m!"Structural stopped-cap repair: {roots.length} roots; \
    {inspected.toList.length} declarations in the combined dependency closure; \
    complete Four Colour and supplied repair histories absent; \
    only the fixed consumer uses the existing terminal witness."
