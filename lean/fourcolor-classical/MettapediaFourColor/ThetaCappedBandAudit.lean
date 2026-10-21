import MettapediaFourColor.ThetaCappedBandInduction
import MettapediaFourColor.ThetaCappedBandBoundaryConsumer
import Lean.Util.CollectAxioms

/-!
# Independent geometry and reconstruction audit for the closed cap class

The native geometry is independent of colouring. The constructive
endpoint uses actual quotient isomorphisms, the shared theta repair,
strict native descent and the uniform analytic band base. The completed
Four Colour theorem and original configuration certificates are excluded.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let geometry := [``FourColor.ThetaWheelEmbedding.occurrence,
    ``FourColor.SingleClusterProjection.iso,
    ``FourColor.ListRotationTransport.next_map,
    ``FourColor.ThetaCappedBand.supplied,
    ``FourColor.ThetaCappedBand.leftQuotientIso,
    ``FourColor.ThetaCappedBand.rightQuotientIso,
    ``FourColor.ThetaCappedBand.projections_commute,
    ``FourColor.ThetaCappedBand.joint_map,
    ``FourColor.ThetaCappedBand.unbounded,
    ``FourColor.ThetaCappedBand.connected,
    ``FourColor.ThetaCappedBand.left_exterior_connected,
    ``FourColor.ThetaCappedBand.right_exterior_connected,
    ``FourColor.ThetaCappedBand.cyclic,
    ``FourColor.ThetaCappedBand.triangular,
    ``FourColor.ThetaCappedBand.dart_balance,
    ``FourColor.ThetaCappedBand.sphere,
    ``FourColor.ThetaCappedBand.left_native,
    ``FourColor.ThetaCappedBand.right_native,
    ``FourColor.ThetaCappedBand.left_dart_decrease,
    ``FourColor.ThetaCappedBand.right_dart_decrease,
    ``FourColor.ThetaCappedBand.two_native_steps,
    ``FourColor.ThetaCappedBandBoundaryConsumer.degree_domain,
    ``FourColor.ThetaCappedBandBoundaryConsumer.no_matched_profile,
    ``FourColor.ThetaCappedBandBoundaryConsumer.no_short_flanked_profile]
  let reconstruction := [``FourColor.ThetaCappedBand.baseIso,
    ``FourColor.ThetaCappedBand.baseColouring,
    ``FourColor.ThetaCappedBand.reconstruct_left,
    ``FourColor.ThetaCappedBand.reconstruct_right,
    ``FourColor.ThetaCappedBand.two_step,
    ``FourColor.ThetaCappedBand.reconstruct_joint,
    ``FourColor.ThetaCappedBand.left_native_reconstruction,
    ``FourColor.ThetaCappedBand.right_native_reconstruction,
    ``FourColor.ThetaCappedBand.closed_induction,
    ``FourColor.ThetaCappedBand.supplied_constructive_chain,
    ``FourColor.ThetaCappedBandBoundaryConsumer.coloured]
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
    (Name.str `Mettapedia.GraphTheory.FourColor.GoertzelV24TwoEdgeCutMinimality
      "GraphBackedVertexMinimalTaitCounterexample")]
  let geometricForbidden := [``FourColor.ThetaWheelListRepair.repair,
    ``FourColor.ThetaWheelJointRepair.reconstruct,
    ``FourColor.ThetaWheelCarrierRepair.reconstruct,
    ``FourColor.AlternatingAnnularBand.colouring]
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
    if root == ``FourColor.ThetaCappedBand.supplied_constructive_chain then
      for required in [``FourColor.ThetaCappedBand.sphere,
          ``FourColor.ThetaCappedBand.joint_map,
          ``FourColor.ThetaCappedBand.leftQuotientIso,
          ``FourColor.ThetaCappedBand.rightQuotientIso,
          ``FourColor.ThetaWheelListRepair.repair,
          ``FourColor.ThetaWheelCarrierRepair.smaller_admissible,
          ``FourColor.SingleClusterCarrier.planar_and_faithful,
          ``FourColor.AlternatingAnnularBand.colouring,
          ``FourColor.ThetaCappedBand.two_step] do
        unless seen.contains required do
          throwError m!"Missing load-bearing part of the constructive chain: {required}"
    if root == ``FourColor.ThetaCappedBand.left_native_reconstruction ||
        root == ``FourColor.ThetaCappedBand.right_native_reconstruction then
      unless seen.contains ``FourColor.QuotientDartColoring.coloring_dart do
        throwError m!"Missing actual complete carrier field in {root}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Closed cap class: {geometry.length} geometry roots; \
    {reconstruction.length} reconstruction roots; {all.toList.length} declarations. \
    Standard axioms only; no complete theorem, reference minimality or original certificate."
