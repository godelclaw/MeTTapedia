import Mettapedia.GraphTheory.FourColor.L0NativeShoreGeometry
import Lean.Util.CollectAxioms

/-! Dependency audit of native L₀ exterior geometry, including actual
vertex deletion, ordered first returns, face-perimeter change and the
existing strict geometric reduction. No colouring-history selection
or complete Four Colour theorem is used. -/

open Lean Elab Command Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let roots : List (Name × List Name) := [
    (``OpenTangleVertexSeparation.connectedAfterTwo_of_primal, []),
    (``OpenTangleVertexSeparation.three_attachment_vertices, []),
    (``OpenTangleVertexSeparation.component_count_bound,
      [``OpenTangleVertexSeparation.three_attachment_vertices]),
    (``BoundaryAlternatingCycles.orbit_count, []),
    (``BoundaryAlternatingCycles.cycle_sum_bound,
      [``Mettapedia.GraphTheory.Hypermap.eulerLhs_le_eulerRhs]),
    (``OpenTangleBoundaryCycles.face_count,
      [``OpenTangleReplacementEuler.observed_face_count,
       ``BoundaryAlternatingCycles.orbit_count]),
    (``L0ShoreBoundary.component_bound,
      [``OpenTangleVertexSeparation.connectedAfterTwo_of_primal]),
    (``L0ShoreBoundary.return_preserves_component,
      [``OpenTangleEulerPresentation.component_alpha]),
    (``L0ShoreBoundary.spherical_mass,
      [``OpenTangleBoundaryCycles.face_count]),
    (``L0ShoreBoundary.component_cycle_counts,
      [``OpenTangleEulerPresentation.defect_nonneg]),
    (``L0ShoreBoundary.disconnected_return,
      [``L0ShoreBoundary.distinct_owner_attachments,
       ``Mettapedia.GraphTheory.PermSwapDecomposition.exists_swapProduct_eq]),
    (``OpenTangleInteriorFaces.right_sameCycle,
      [``OpenTangleMarkedFace.compose_sameCycle_iff]),
    (``OpenTangleInteriorFaces.face_card_split, []),
    (``L0NativeShoreGeometry.disconnected_face_increases,
      [``OpenTanglePortReplacement.exterior_sameCycle_iff,
       ``OpenTangleInteriorFaces.face_card_split,
       ``OpenTangleInteriorFaces.right_sameCycle]),
    (``L0NativeShoreGeometry.connected_and_cyclic,
      [``L0ShoreBoundary.disconnected_return,
       ``L0NativeShoreGeometry.disconnected_face_increases]),
    (``L0NativeShoreGeometry.ordered_return,
      [``L0NativeShoreGeometry.connected_and_cyclic]),
    (``L0NativeShoreGeometry.reduction_geometry,
      [``L0NativeShoreGeometry.connected_and_cyclic,
       ``FullereneL0Geometry.smaller_geometry])]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let forbidden : List Name := [
    `sorryAx, `Lean.ofReduceBool, `FourColor, `MettapediaFourColor,
    `Mettapedia.GraphTheory.Basic,
    `Mettapedia.GraphTheory.FourColor.SourceReconstructionClassical,
    `Mettapedia.GraphTheory.FourColor.L0SignedCountObstruction]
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
        throwError m!"Missing geometric dependency in {root}: {name}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
  logInfo m!"Native L0 shore geometry: {roots.length} roots; {all.toList.length} declarations; \
    actual vertex deletion, ordered return, literal face lengths and strict geometric reduction. \
    No complete Four Colour theorem, catalogue certificate or successful-choice supply."
