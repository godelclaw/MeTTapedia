import MettapediaFourColor.MixedCapGeometry
import Lean.Util.CollectAxioms

/-!
# Independent geometry and complete-witness audit of mixed constructors

The geometric class, exact quotients and native descent are checked
independently of colouring. Reconstruction uses the actual uniform list
arguments and analytic terminal field. The complete Four Colour theorem,
reference noncolourability and original configuration certificates are absent.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let geometry := [``FourColor.CoupledCapTemplates.original,
    ``FourColor.CoupledCapTemplates.exchanged,
    ``FourColor.EvenWheelCapTemplate.certified,
    ``FourColor.EvenWheelCapTemplate.occurrence,
    ``FourColor.CappedAnnulus.sphere,
    ``FourColor.CappedAnnulus.left_map,
    ``FourColor.CappedAnnulus.right_map,
    ``FourColor.CappedAnnulus.projections_commute,
    ``FourColor.CappedAnnulus.joint_map,
    ``FourColor.CappedAnnulus.CapCluster.left_cluster_connected,
    ``FourColor.CappedAnnulus.CapCluster.right_cluster_connected,
    ``FourColor.CappedAnnulus.CapCluster.left_exterior_connected,
    ``FourColor.CappedAnnulus.CapCluster.right_exterior_connected,
    ``FourColor.CappedAnnulus.CapCluster.leftQuotientIso,
    ``FourColor.CappedAnnulus.CapCluster.rightQuotientIso,
    ``FourColor.CappedAnnulus.CapCluster.left_planar,
    ``FourColor.CappedAnnulus.CapCluster.right_planar,
    ``FourColor.CappedAnnulus.CapCluster.left_strict_darts,
    ``FourColor.CappedAnnulus.CapCluster.right_strict_darts,
    ``FourColor.MixedCapFamily.projection,
    ``FourColor.MixedCapFamily.clusterData,
    ``FourColor.MixedCapFamily.native_left,
    ``FourColor.MixedCapFamily.native_right,
    ``FourColor.MixedCapFamily.two_native_steps,
    ``FourColor.MixedCapFamily.left_dart_decrease,
    ``FourColor.MixedCapFamily.right_dart_decrease,
    ``FourColor.MixedCapFamily.unbounded,
    ``FourColor.MixedCapConsumers.Exchanged.degree_domain,
    ``FourColor.MixedCapConsumers.Exchanged.recognition_obstruction,
    ``FourColor.MixedCapConsumers.Exchanged.geometric_domain,
    ``FourColor.MixedCapConsumers.Exchanged.sphere]
  let reconstruction := [``FourColor.InducedCoreReconstruction.reconstruct,
    ``FourColor.ThreeColourPathRelation.append_allows,
    ``FourColor.ThreeColourPathRelation.summary_exact,
    ``FourColor.ThreeColourPathRelation.triangle_paths,
    ``FourColor.ThreeColourPathRelation.realize,
    ``FourColor.ChordedThetaListRepair.repair,
    ``FourColor.RimPatchRepair.reconstruct,
    ``FourColor.RimPatchRepair.native_reconstruction,
    ``FourColor.CappedAnnulus.reconstruct_joint,
    ``FourColor.CappedAnnulus.CapCluster.left_reconstruct,
    ``FourColor.CappedAnnulus.CapCluster.right_reconstruct,
    ``FourColor.MixedCapFamily.repairs,
    ``FourColor.MixedCapFamily.two_repairs,
    ``FourColor.MixedCapFamily.closed_induction,
    ``FourColor.MixedCapFamily.native_left_reconstruction,
    ``FourColor.MixedCapFamily.native_right_reconstruction,
    ``FourColor.MixedCapFamily.supplied_constructive_chain,
    ``FourColor.MixedCapConsumers.Exchanged.coloured,
    ``FourColor.MixedCapConsumers.WheelExchanged.coloured]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.Bulk,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.WheelComplete,
    `FourColor.P2Replay62, `FourColor.DiamondProfileData,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `FourColor.check_reducible_valid, `FourColor.check_reducible_valid_num,
    `FourColor.check_reducible_valid_at, `FourColor.reducible_all,
    `FourColor.MinimalExceptionalEmbedding, `FourColor.ReferenceEvenWheelExclusion,
    `FourColor.ReferenceJointWheelExclusion, `FourColor.Hypermap.MinimalCounterExample,
    `FourColor.ThetaWheelFiveSevenExample.baseColour,
    `FourColor.ThetaWheelFiveSevenExample.colouring,
    `FourColor.ThetaWheelSevenSevenExample.baseColour,
    `FourColor.ThetaWheelSevenSevenExample.colouring,
    `FourColor.JointWheelEightExample.baseColour,
    `FourColor.JointWheelEightExample.colouring,
    (Name.str `Mettapedia.GraphTheory.FourColor.GoertzelV24TwoEdgeCutMinimality
      "GraphBackedVertexMinimalTaitCounterexample")]
  let geometricForbidden := [``FourColor.InducedCoreReconstruction.reconstruct,
    ``FourColor.ThetaWheelListRepair.repair, ``FourColor.EvenWheelListRepair.repair,
    ``FourColor.ChordedThetaListRepair.repair, ``FourColor.RimPatchRepair.reconstruct,
    ``FourColor.ThreeColourPathRelation.triangle_paths,
    ``FourColor.AlternatingAnnularBand.colouring, ``FourColor.MixedCapFamily.repairs]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut all : NameSet := {}
  for root in geometry ++ reconstruction do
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
        if geometry.contains root && geometricForbidden.any (·.isPrefixOf name) then
          throwError m!"Colouring used by geometric root {root}: {name}"
        if let some info := env.find? name then
          todo := info.getUsedConstantsAsSet.toList ++ todo
    if root == ``FourColor.MixedCapFamily.supplied_constructive_chain then
      for required in [``FourColor.CappedAnnulus.sphere,
          ``FourColor.CappedAnnulus.joint_map,
          ``FourColor.CappedAnnulus.reconstruct_joint,
          ``FourColor.InducedCoreReconstruction.reconstruct,
          ``FourColor.ThetaWheelListRepair.repair,
          ``FourColor.EvenWheelListRepair.repair,
          ``FourColor.ChordedThetaListRepair.repair,
          ``FourColor.SingleClusterCarrier.planar_and_faithful,
          ``FourColor.QuotientDartGeometry.strict_darts,
          ``FourColor.AlternatingAnnularBand.colouring] do
        unless seen.contains required do
          throwError m!"Missing part of the actual mixed chain: {required}"
    if root == ``FourColor.MixedCapFamily.native_left_reconstruction ||
        root == ``FourColor.MixedCapFamily.native_right_reconstruction then
      unless seen.contains ``FourColor.QuotientDartColoring.coloring_dart do
        throwError m!"Missing complete carrier witness in {root}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
  logInfo m!"Mixed cap class: {geometry.length} geometry roots; \
    {reconstruction.length} reconstruction roots; {all.toList.length} declarations. \
    Standard axioms only; no complete theorem, reference minimality, original certificate \
    or example-colouring table."
