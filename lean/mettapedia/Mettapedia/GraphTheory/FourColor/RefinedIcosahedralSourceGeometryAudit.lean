import Mettapedia.GraphTheory.FourColor.RefinedIcosahedralSourceGeometry
import Lean.Util.CollectAxioms

/-! Audit independently derived source topology and its actual stopped
reconstruction consumers. Enlarged constructor closure remains open. -/

open Lean Elab Command
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let roots : List (Name × List Name) := [
    (``TriangularRefinementConnectivity.same_cell,
      [``TriangularRefinementConnectivity.up_to_root]),
    (``TriangularRefinementConnectivity.connected,
      [``TriangularRefinementConnectivity.lift_coarse_walk]),
    (``TriangularRefinementConnectivity.vertexRotationCyclic,
      [``TriangularRefinement.map_cubic3]),
    (``TriangularRefinementConnectivity.isCubic, []),
    (``ShortFacialBridgeFreedom.two_sided,
      [``ShortFacialBridgeFreedom.no_short_power]),
    (``ShortFacialBridgeFreedom.bridge_free,
      [``ShortFacialBridgeFreedom.two_sided,
       ``DualTruncateMapGeometry.edgeBridgeFree_of_facesTwoSided]),
    (``TriangularRefinementNeighbourhoods.internal_neighbours, []),
    (``TriangularRefinementNeighbourhoods.neighbour_injective,
      [``TriangularRefinementNeighbourhoods.internal_neighbours]),
    (``TriangularRefinementNeighbourhoods.bridge_free,
      [``ShortFacialBridgeFreedom.bridge_free,
       ``TriangularRefinementNeighbourhoods.neighbour_injective,
       ``TriangularRefinementFaceLengths.short_faces_of_coarse]),
    (``TriangularRefinementCurvature.five_iff_corner,
      [``TriangularRefinementFaceLengths.corner_card,
       ``TriangularRefinementCurvature.up_interior_six]),
    (``TriangularRefinementCurvature.fiveDarts_card,
      [``TriangularRefinementCurvature.five_iff_corner,
       ``TriangularRefinementFaceLengths.corner_injective]),
    (``TriangularRefinementCurvature.pentagons_fibre_count, []),
    (``TriangularRefinementCurvature.euler,
      [``TriangularRefinementCurvature.pentagons_twelve,
       ``GoertzelV24FaceOrbitIncidence.sum_card_orbitFaceDarts_eq_card_darts]),
    (``RefinedIcosahedralConnectivity.coarse_connected,
      [``RefinedIcosahedralConnectivity.cell_to_zero]),
    (``RefinedIcosahedralSourceGeometry.coarse_neighbours_distinct, []),
    (``RefinedIcosahedralSourceGeometry.pentagons_twelve,
      [``TriangularRefinementCurvature.pentagons_twelve,
       ``RefinedIcosahedralFaceSupply.coarse_face_five]),
    (``RefinedIcosahedralSourceGeometry.source_class,
      [``RefinedIcosahedralSourceGeometry.euler,
       ``RefinedIcosahedralSourceGeometry.bridge_free,
       ``RefinedIcosahedralConnectivity.primal_connected,
       ``RefinedIcosahedralConnectivity.vertex_rotation_cyclic]),
    (``RefinedIcosahedralSourceGeometry.stopped_descent,
      [``RefinedIcosahedralSourceGeometry.source_class,
       ``RefinedIcosahedralFaceSupply.stopped_descent]),
    (``RefinedIcosahedralSourceGeometry.native_two_steps,
      [``RefinedIcosahedralSourceGeometry.source_class,
       ``RefinedIcosahedralFaceSupply.native_two_steps])]
  let forbidden : List Name := [
    `sorryAx, `Lean.ofReduceBool, `FourColor, `MettapediaFourColor,
    `Mettapedia.GraphTheory.FourColor.RefinedTerminalPalette,
    `Mettapedia.GraphTheory.FourColor.GoertzelV24FiveTubeExclusion,
    `Mettapedia.GraphTheory.FourColor.ZigzagRing.five_tube_normalize,
    `Mettapedia.GraphTheory.FourColor.ZigzagRing.tube_support_eq,
    `Mettapedia.GraphTheory.FourColor.ZigzagRing.full_transfer_after_word_bound]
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
    let axioms ← liftCoreM <| collectAxioms root
    for name in axioms do
      unless allowed.contains name do
        throwError m!"Unexpected axiom in {root}: {name}"
    logInfo m!"Audited {root}: {axioms.toList}"
  logInfo m!"Independent refined source topology: {roots.length} roots; \
    {inspected.toList.length} declarations; no complete Four Colour theorem."
