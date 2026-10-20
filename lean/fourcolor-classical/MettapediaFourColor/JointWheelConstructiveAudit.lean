import MettapediaFourColor.JointWheelCarrierRepair
import MettapediaFourColor.JointWheelPacking
import Lean.Util.CollectAxioms

/-!
# Constructive dependency audit for separated joint wheel reductions

The geometric operation, one complete reconstruction, exact dart
accounting and quantitative centre packing are audited independently of
minimal counterexamples. Original reducibility certificates, completed
Four Colour theorems and native noncolourability adapters are forbidden.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.MatchedWheelOccurrence.ofModel,
    ``FourColor.MatchedWheelOccurrence.Data.cluster_connected,
    ``FourColor.JointWheelQuotient.quotient_eq,
    ``FourColor.JointWheelQuotient.petalVertex_injective,
    ``FourColor.JointWheelQuotient.strict_darts,
    ``FourColor.JointWheelReconstruction.exists_cycle,
    ``FourColor.JointWheelReconstruction.proper,
    ``FourColor.JointWheelReconstruction.reconstruct,
    ``FourColor.JointWheelReconstruction.reconstruct_unchanged,
    ``FourColor.JointWheelExterior.connected,
    ``FourColor.JointWheelCarrierConnected.connected,
    ``FourColor.JointWheelRegionCounts.vertex_count,
    ``FourColor.JointWheelRegionCounts.dart_count,
    ``FourColor.JointWheelRegionCounts.edge_count,
    ``FourColor.JointWheelFaceRank.summed_rank,
    ``FourColor.JointWheelCarrierPlanar.planar_and_faithful,
    ``FourColor.JointWheelCarrierRepair.reconstruct,
    ``FourColor.JointWheelCarrierRepair.smaller_admissible,
    ``FourColor.SeparatedStarPacking.mem_ball_iff,
    ``FourColor.SeparatedStarPacking.card_ball,
    ``FourColor.SeparatedStarPacking.exists_packing,
    ``FourColor.SeparatedStarPacking.supplied_packing,
    ``FourColor.JointWheelPacking.support_within,
    ``FourColor.JointWheelPacking.separated_guards]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.Bulk,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.WheelComplete,
    `FourColor.P2Replay62, `FourColor.DiamondProfileData,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `FourColor.check_reducible_valid, `FourColor.check_reducible_valid_num,
    `FourColor.check_reducible_valid_at, `FourColor.reducible_all,
    `FourColor.MinimalExceptionalEmbedding, `FourColor.ReferenceEvenWheelExclusion,
    `FourColor.ReferenceSixStarSupply, `FourColor.ReferenceCurvatureLocalization,
    `FourColor.EvenWheelNativeRepair, `FourColor.EvenWheelCarrierRepair,
    (Name.str `Mettapedia.GraphTheory.FourColor.GoertzelV24TwoEdgeCutMinimality
      "GraphBackedVertexMinimalTaitCounterexample"),
    `FourColor.Hypermap.MinimalCounterExample]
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
          throwError m!"Forbidden constructive dependency in {root}: {name}"
        if let some info := env.find? name then
          todo := info.getUsedConstantsAsSet.toList ++ todo
    if root == ``FourColor.JointWheelCarrierRepair.reconstruct then
      for needed in [``FourColor.JointWheelCarrierPlanar.planar_and_faithful,
          ``FourColor.QuotientDartColoring.coloring_dart,
          ``FourColor.JointWheelReconstruction.reconstruct,
          ``FourColor.EvenWheelListRepair.repair] do
        unless seen.contains needed do
          throwError m!"Missing actual joint witness interpretation: {needed}"
    if root == ``FourColor.JointWheelCarrierPlanar.planar_and_faithful then
      for needed in [``FourColor.JointWheelExterior.connected,
          ``FourColor.JointWheelRegionCounts.vertex_count,
          ``FourColor.JointWheelRegionCounts.edge_count,
          ``FourColor.JointWheelFaceRank.summed_rank] do
        unless seen.contains needed do
          throwError m!"Missing actual batch geometry: {needed}"
    if root == ``FourColor.JointWheelCarrierRepair.smaller_admissible then
      unless seen.contains ``FourColor.JointWheelQuotient.strict_darts do
        throwError "Missing strict descent on original retained darts"
    if root == ``FourColor.SeparatedStarPacking.supplied_packing then
      for needed in [``FourColor.SeparatedStarPacking.exists_packing,
          ``FourColor.SeparatedStarPacking.card_ball,
          ``FourColor.SphericalSixStarSupply.defects_twelve] do
        unless seen.contains needed do
          throwError m!"Missing geometric supply argument: {needed}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Constructive joint wheels: {roots.length} roots; {all.toList.length} declarations. \
    No minimal-counterexample premise, original configuration certificate or complete theorem. \
    Standard axioms only."
