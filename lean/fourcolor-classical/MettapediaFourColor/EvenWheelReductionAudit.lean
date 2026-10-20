import MettapediaFourColor.EvenWheelCarrierConsumers
import Lean.Util.CollectAxioms

open Lean Elab Command
open Mettapedia.GraphTheory.FourColor.GoertzelV24PlanarBondBoundaryOrder

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.TriangularRotationFaces.two_sided,
    ``FourColor.EvenWheelFaceRank.face_dual_connected,
    ``FourColor.EvenWheelFaceRank.not_kept_iff,
    ``FourColor.EvenWheelFaceRank.removed_face_iff,
    ``FourColor.EvenWheelFaceRank.removedFacesEquivPure,
    ``FourColor.EvenWheelFaceRank.bound,
    ``FourColor.EvenWheelFaceRank.removed_face_rank_bound,
    ``FourColor.QuotientRegionCounts.outsideEquiv,
    ``FourColor.QuotientRegionCounts.vertex_count,
    ``FourColor.QuotientRegionCounts.removedDartEquiv,
    ``FourColor.QuotientRegionCounts.original_node_count,
    ``FourColor.QuotientRegionCounts.edge_count,
    ``FourColor.EvenWheelCarrierPlanar.original_connected,
    ``FourColor.EvenWheelCarrierPlanar.original_euler,
    ``FourColor.EvenWheelCarrierPlanar.euler_lower,
    ``FourColor.EvenWheelCarrierPlanar.planar_and_faithful,
    ``FourColor.QuotientDartColoring.value_dart,
    ``FourColor.QuotientDartColoring.coloring,
    ``FourColor.QuotientDartColoring.coloring_dart,
    ``FourColor.EvenWheelCarrierRepair.reconstruct,
    ``FourColor.EvenWheelCarrierRepair.smaller_admissible,
    ``FourColor.EvenWheelCarrierRepair.not_colorable,
    ``FourColor.EvenWheelCarrierRepair.smaller_counterexample,
    ``FourColor.EvenWheelCarrierRepair.exclude_of_reference_minimal,
    ``FourColor.EvenWheelCarrierConsumers.six_reduction,
    ``FourColor.EvenWheelCarrierConsumers.eight_reduction]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.Bulk,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.P2Replay62,
    `FourColor.DiamondProfileData, `FourColor.WheelRepairData,
    `FourColor.ExceptionalRepairData, `FourColor.check_reducible_valid,
    `FourColor.check_reducible_valid_num, `FourColor.check_reducible_valid_at]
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
    if root == ``FourColor.EvenWheelCarrierConsumers.six_reduction ||
        root == ``FourColor.EvenWheelCarrierConsumers.eight_reduction then
      for needed in [``FourColor.EvenWheelCarrierRepair.reconstruct,
          ``FourColor.EvenWheelNativeRepair.reconstruct,
          ``FourColor.EvenWheelListRepair.repair,
          ``FourColor.EvenWheelCarrierPlanar.planar_and_faithful,
          ``FourColor.EvenWheelCarrierConnected.connected,
          ``FourColor.EvenWheelCarrierConnected.label_surjective,
          ``FourColor.EvenWheelCarrierConnected.face_count_balance,
          ``FourColor.EvenWheelFaceRank.removedFacesEquivPure,
          ``FourColor.EvenWheelNativeRepair.contracted_connected,
          ``pureSideFace_cycleRankBound_of_connected,
          ``FourColor.QuotientRegionCounts.vertex_count,
          ``FourColor.QuotientRegionCounts.edge_count,
          ``FourColor.QuotientDartColoring.coloring_dart,
          ``FourColor.EvenWheelDartCarrier.strict_darts] do
        unless seen.contains needed do
          throwError m!"Missing joint reduction argument in {root}: {needed}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Native matched-wheel planar reduction: {roots.length} roots; \
    {all.toList.length} declarations."
