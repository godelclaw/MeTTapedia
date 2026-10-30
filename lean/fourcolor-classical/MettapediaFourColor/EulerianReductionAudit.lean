import MettapediaFourColor.EulerianTwoStarReduction
import MettapediaFourColor.EulerianFourStarReconstruction
import MettapediaFourColor.EulerianColouring
import MettapediaFourColor.EulerianSimpleColouring
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.EulerianSphere.ordered_supply,
    ``FourColor.EulerianSphere.ofSimple,
    ``FourColor.EulerianStarColouring.even_path,
    ``FourColor.EulerianStarColouring.restore_fold,
    ``FourColor.EulerianDartGeometry.coincident_rim_is_base,
    ``FourColor.EulerianTwoStar.face_conjugate,
    ``FourColor.EulerianTwoStar.connected_reduced,
    ``FourColor.EulerianTwoStar.sphere_reduced,
    ``FourColor.EulerianTwoStar.even_reduced,
    ``FourColor.EulerianTwoStar.reconstruct,
    ``FourColor.EulerianTwoStar.degree_two_reduction,
    ``FourColor.EulerianFourStar.chart_injective,
    ``FourColor.EulerianFourStar.rotation_firstReturn,
    ``FourColor.EulerianFourStar.cyclic_reduced,
    ``FourColor.EulerianFourStar.sphere_reduced,
    ``FourColor.EulerianFourStar.even_reduced,
    ``FourColor.EulerianFourStar.other_pair_equal,
    ``FourColor.EulerianFourStar.reconstruct,
    ``FourColor.EulerianFourStar.degree_four_reduction,
    ``FourColor.EulerianSpherePlanarity.presentation,
    ``FourColor.EulerianSpherePlanarity.embedded,
    ``FourColor.EulerianFourStarCore.embedding_rotation,
    ``FourColor.EulerianFourStarSupply.no_blocked_core,
    ``FourColor.EulerianFourStarSupply.legal_pair,
    ``FourColor.EulerianFourStarSupply.supplied_fold,
    ``FourColor.EulerianColouring.three_colourable,
    ``FourColor.EulerianColouring.four_colourable,
    ``FourColor.EulerianSimpleColouring.three_colourable,
    ``FourColor.EulerianSimpleColouring.four_colourable]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.Bulk,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.TriangleChainComplete,
    `FourColor.P2Replay62, `FourColor.WheelComplete,
    `FourColor.DiamondProfileData, `FourColor.WheelRepairData,
    `FourColor.ExceptionalRepairData, `FourColor.check_reducible_valid,
    `FourColor.check_reducible_valid_num, `FourColor.check_reducible_valid_at,
    `FourColor.Hypermap.MinimalCounterExample,
    `FourColor.MinimalExceptionalEmbedding]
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
    if root == ``FourColor.EulerianTwoStar.degree_two_reduction then
      for required in [``FourColor.EulerianTwoStar.sphere_reduced,
          ``FourColor.EulerianTwoStar.connected_reduced,
          ``FourColor.EulerianTwoStar.face_conjugate,
          ``FourColor.EulerianTwoStar.vertex_count,
          ``FourColor.EulerianTwoStar.dart_count_reduced,
          ``FourColor.EulerianTwoStar.even_reduced,
          ``FourColor.EulerianTwoStar.reconstruct,
          ``FourColor.EulerianTwoStar.induced_adjacency,
          ``FourColor.EulerianDartGeometry.coincident_rim_is_base,
          ``FourColor.EulerianSphere.curvature] do
        unless seen.contains required do
          throwError m!"Missing native reduction argument in {root}: {required}"
    if root == ``FourColor.EulerianFourStar.degree_four_reduction then
      for required in [``FourColor.EulerianFourStar.sphere_reduced,
          ``FourColor.EulerianFourStar.connected_reduced,
          ``FourColor.EulerianFourStar.cyclic_reduced,
          ``FourColor.EulerianFourStar.rotation_firstReturn,
          ``FourColor.EulerianFourStar.folded_vertex_count,
          ``FourColor.EulerianFourStar.dart_count,
          ``FourColor.EulerianFourStar.even_reduced,
          ``FourColor.EulerianFourStar.reconstruct,
          ``FourColor.EulerianFourStar.other_pair_equal,
          ``FourColor.EulerianFourStar.edge_preserved_away,
          ``FourColor.EulerianStarColouring.even_path,
          ``FourColor.EulerianSphere.curvature] do
        unless seen.contains required do
          throwError m!"Missing native fold argument in {root}: {required}"
    if root == ``FourColor.EulerianColouring.three_colourable then
      for required in [``FourColor.EulerianSphere.ordered_supply,
          ``FourColor.EulerianFourStarSupply.legal_pair,
          ``FourColor.EulerianFourStarSupply.no_blocked_core,
          ``FourColor.EulerianFourStarCore.embedding_rotation,
          ``FourColor.EulerianSpherePlanarity.presentation,
          ``FourColor.EmbeddedPermutationCore.returnCode_edges,
          ``FourColor.FourSpokeObstruction.separated_faces,
          ``FourColor.EulerianTwoStar.sphere_reduced,
          ``FourColor.EulerianTwoStar.even_reduced,
          ``FourColor.EulerianTwoStar.strict_darts,
          ``FourColor.EulerianTwoStar.reconstruct,
          ``FourColor.EulerianFourStar.sphere_reduced,
          ``FourColor.EulerianFourStar.even_reduced,
          ``FourColor.EulerianFourStar.reduced_dart_count,
          ``FourColor.EulerianFourStar.reconstruct,
          ``FourColor.EulerianFourStar.other_pair_equal] do
        unless seen.contains required do
          throwError m!"Missing intrinsic supply or reconstruction in {root}: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Intrinsic Eulerian three-colouring and native reductions: \
    {roots.length} roots; {all.toList.length} declarations."
