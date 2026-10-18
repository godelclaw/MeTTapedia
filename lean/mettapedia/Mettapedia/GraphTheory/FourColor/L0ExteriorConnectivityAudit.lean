import Mettapedia.GraphTheory.FourColor.L0ExteriorConnectivity
import Lean.Util.CollectAxioms

/-! Dependency audit of connected-exterior supply and its literal strict
reduction consumer, using only the original expanded map's geometry. -/

open Lean Elab Command Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let roots : List (Name × List Name) := [
    (``L0ExteriorConnectivity.exterior_adj_iff, []),
    (``L0ExteriorConnectivity.seam_adj_iff, []),
    (``L0ExteriorConnectivity.core_port_packing, []),
    (``L0ExteriorConnectivity.portsAt_card_le_two,
      [``L0ExteriorConnectivity.core_port_packing,
       ``L0ExteriorConnectivity.core_adj,
       ``L0ExteriorConnectivity.seam_adj_iff]),
    (``L0ExteriorConnectivity.exterior_neighbour,
      [``L0ExteriorConnectivity.portsAt_card_le_two]),
    (``L0ExteriorConnectivity.component_boundary_card,
      [``OpenTangleExteriorCutTransfer.exterior_boundary_card,
       ``L0ExteriorConnectivity.component_internal_cut_zero]),
    (``L0ExteriorConnectivity.crossing_port_exists,
      [``L0ExteriorConnectivity.seam_adj_iff]),
    (``L0ExteriorConnectivity.two_component_crossing_le_six,
      [``L0ExteriorConnectivity.crossingPort_injective,
       ``L0ExteriorConnectivity.different_component_ports]),
    (``L0ExteriorConnectivity.component_has_two_vertices,
      [``L0ExteriorConnectivity.exterior_neighbour]),
    (``L0ExteriorConnectivity.exteriorGraph_connected,
      [``CubicPairDeletionConnectivity.hasCycleOnSide_of_two_le_card_of_crossing_le_three,
       ``L0ExteriorConnectivity.two_component_crossing_le_six,
       ``L0ExteriorConnectivity.component_has_two_vertices]),
    (``L0ExteriorConnectivity.connected_of_original_geometry,
      [``L0ExteriorConnectivity.exteriorGraph_connected,
       ``L0ExteriorConnectivity.sideReach_of_exterior_reachable]),
    (``L0ExteriorConnectivity.original_regular,
      [``GoertzelV24RotationSystemPrimalGraphBacking.primalDartEquiv,
       ``RotationSystemExactTransport.cubic]),
    (``L0ExteriorConnectivity.connected,
      [``L0ExteriorConnectivity.original_regular,
       ``PartialCubicDartSeparation.Realization.girth_of_cyclicallyFive,
       ``L0ExteriorConnectivity.connected_of_original_geometry]),
    (``L0ExteriorConnectivity.smaller_geometry,
      [``L0ExteriorConnectivity.connected,
       ``FullereneL0Geometry.smaller_geometry])]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let forbidden : List Name := [
    `sorryAx, `Lean.ofReduceBool, `FourColor, `MettapediaFourColor,
    `Mettapedia.GraphTheory.Basic,
    `Mettapedia.GraphTheory.FourColor.SourceReconstructionClassical,
    `Mettapedia.GraphTheory.FourColor.WheelRepairData,
    `Mettapedia.GraphTheory.FourColor.ExceptionalRepairData,
    `Mettapedia.GraphTheory.FourColor.L0NativeShoreGeometry,
    `Mettapedia.GraphTheory.FourColor.L0NativeCyclicShoreGeometry]
  let mut all : NameSet := {}
  for (root, required) in roots do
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
  logInfo m!"L0 exterior connectivity: {roots.length} roots; {all.toList.length} declarations; \
    standard axioms only. Original endpoint-simple cubic cyclic-five geometry \
    supplies connected exterior and the literal four-vertex strict reduction. \
    No smaller facial-length guard, successful colouring selector, classical \
    complete theorem or bulk repair data is used."
