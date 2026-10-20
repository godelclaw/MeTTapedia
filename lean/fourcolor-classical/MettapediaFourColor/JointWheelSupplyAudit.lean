import MettapediaFourColor.JointWheelSupply
import MettapediaFourColor.JointWheelIdentity
import MettapediaFourColor.JointWheelLevelSeparation
import MettapediaFourColor.TriangularRotationSphere
import Lean.Util.CollectAxioms

/-! Dependency audit of constructive occurrence supply and empty identity. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.GeometricWheelIndependentHats.independent,
    ``FourColor.GeometricMatchedWheel.occurrence,
    ``FourColor.GeometricMatchedWheel.occurrence_cluster_iff,
    ``FourColor.GeometricWheelHatPaths.interior_survives,
    ``FourColor.GeometricWheelOpenBoundary.connected,
    ``FourColor.GeometricWheelOpenBoundary.occurrence_boundary,
    ``FourColor.JointWheelSupply.recognize,
    ``FourColor.JointWheelSupply.recognize_boundary,
    ``FourColor.JointWheelSupply.supplied,
    ``FourColor.JointWheelIdentity.graphIso,
    ``FourColor.JointWheelIdentity.dartEquiv,
    ``FourColor.JointWheelIdentity.permutations,
    ``FourColor.JointWheelLevelSeparation.separated_guards,
    ``FourColor.TriangularRotationSphere.triangles,
    ``FourColor.TriangularRotationSphere.of_curvature]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.Bulk,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.WheelComplete,
    `FourColor.P2Replay62, `FourColor.DiamondProfileData,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `FourColor.check_reducible_valid, `FourColor.reducible_all,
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
          throwError m!"Forbidden occurrence-supply dependency in {root}: {name}"
        if let some info := env.find? name then
          todo := info.getUsedConstantsAsSet.toList ++ todo
    if root == ``FourColor.JointWheelSupply.supplied then
      for needed in [``FourColor.SeparatedStarPacking.supplied_packing,
          ``FourColor.GeometricMatchedWheel.occurrence,
          ``FourColor.GeometricWheelIndependentHats.independent,
          ``FourColor.GeometricWheelOpenBoundary.occurrence_boundary,
          ``FourColor.JointWheelPacking.separated_guards] do
        unless seen.contains needed do
          throwError m!"Missing actual supply or geometric guard: {needed}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Constructive occurrence supply: {roots.length} roots; \
    {all.toList.length} declarations. \
    No minimal-counterexample premise, original certificate or complete Four Colour theorem. \
    Standard axioms only."
