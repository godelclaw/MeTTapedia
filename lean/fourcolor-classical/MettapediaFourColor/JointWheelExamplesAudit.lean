import MettapediaFourColor.JointWheelPositiveGeometry
import Lean.Util.CollectAxioms

/-! Dependency audit for two inhabited, colourable multi-wheel spheres. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.JointWheelPairedExample.decoded_row,
    ``FourColor.JointWheelPairedExample.sphere,
    ``FourColor.JointWheelPairedExample.hub_order,
    ``FourColor.JointWheelPairedExample.matched_degrees,
    ``FourColor.JointWheelPairedExample.boundaries,
    ``FourColor.JointWheelPairedExample.colouring,
    ``FourColor.JointWheelPairedExample.actual_consumer,
    ``FourColor.JointWheelPairedExample.quotient_vertices,
    ``FourColor.JointWheelPairedExample.retained_darts,
    ``FourColor.JointWheelPairedExample.geometric_domain,
    ``FourColor.JointWheelEightExample.decoded_row,
    ``FourColor.JointWheelEightExample.sphere,
    ``FourColor.JointWheelEightExample.hub_order,
    ``FourColor.JointWheelEightExample.matched_degrees,
    ``FourColor.JointWheelEightExample.boundaries,
    ``FourColor.JointWheelEightExample.colouring,
    ``FourColor.JointWheelEightExample.actual_consumer,
    ``FourColor.JointWheelEightExample.quotient_vertices,
    ``FourColor.JointWheelEightExample.retained_darts,
    ``FourColor.JointWheelEightExample.geometric_domain]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.Bulk,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.WheelComplete,
    `FourColor.P2Replay62, `FourColor.DiamondProfileData,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `FourColor.MinimalExceptionalEmbedding, `FourColor.ReferenceEvenWheelExclusion,
    `FourColor.ReferenceSixStarSupply, `FourColor.ReferenceCurvatureLocalization,
    `FourColor.ReferenceJointWheelExclusion, `FourColor.EvenWheelNativeRepair,
    `FourColor.EvenWheelCarrierRepair, `FourColor.Hypermap.MinimalCounterExample,
    (Name.str `Mettapedia.GraphTheory.FourColor.GoertzelV24TwoEdgeCutMinimality
      "GraphBackedVertexMinimalTaitCounterexample")]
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
          throwError m!"Forbidden concrete-consumer dependency in {root}: {name}"
        if let some info := env.find? name then
          todo := info.getUsedConstantsAsSet.toList ++ todo
    if root == ``FourColor.JointWheelPairedExample.actual_consumer ||
        root == ``FourColor.JointWheelEightExample.actual_consumer then
      for needed in [``FourColor.JointWheelCarrierRepair.reconstruct,
          ``FourColor.JointWheelCarrierPlanar.planar_and_faithful,
          ``FourColor.EvenWheelListRepair.repair,
          ``FourColor.RankedGraphConnectivity.connected] do
        unless seen.contains needed do
          throwError m!"Missing concrete embedding, boundary or reconstruction: {needed}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Actual colourable joint-wheel consumers: {roots.length} roots; \
    {all.toList.length} declarations. No minimal-counterexample premise, original certificate \
    or complete Four Colour theorem. Standard axioms only."
