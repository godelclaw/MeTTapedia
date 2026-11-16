import MettapediaFourColor.CoreWheelEntrySource
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.CoreQuotientDegreeDrop.three_neighbours,
    ``FourColor.CoreWheelEntry.consecutive,
    ``FourColor.CoreWheelEntry.hat_member,
    ``FourColor.CoreWheelEntry.triple,
    ``FourColor.CoreWheelEntry.degree_drop,
    ``FourColor.CoreWheelEntry.supplied_low,
    ``FourColor.CoreWheelEntrySource.supplied,
    ``FourColor.CoreWheelEntrySource.original_alternative]
  let forbidden := [`FourColor.NativeCoreCurvature.supplied_low,
    `FourColor.NativeCoreCurvature.budget, `FourColor.CoreFringeCurvature.supplied_low,
    `FourColor.CoreFringeCurvature.spherical_supplier, `FourColor.CoreFringeCurvature.remote_budget,
    `sorryAx, `Lean.ofReduceBool, `FourColor.Bulk,
    `FourColor.Present, `FourColor.Configurations,
    `FourColor.theConfig, `FourColor.theRedpart, `FourColor.Discharge,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.TriangleChainComplete,
    `FourColor.P2Replay62, `FourColor.WheelComplete,
    `FourColor.DiamondProfileData, `FourColor.WheelRepairData,
    `FourColor.ExceptionalRepairData, `FourColor.NativePentacapReduction,
    `FourColor.check_reducible_valid, `FourColor.check_reducible_valid_num,
    `FourColor.check_reducible_valid_at,
    `FourColor.Hypermap.MinimalCounterExample, `FourColor.MinimalExceptionalEmbedding,
    `FourColor.ReferenceEvenWheelExclusion, `FourColor.ReferenceSixStarSupply,
    `Mettapedia.GraphTheory.FourColor.L0TwoFaceMinimumRepair,
    `Mettapedia.GraphTheory.FourColor.L0NativeTwoFaceRepair,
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
          throwError m!"Forbidden dependency in {root}: {name}"
        if let some info := env.find? name then
          todo := info.getUsedConstantsAsSet.toList ++ todo
    if root == ``FourColor.CoreWheelEntrySource.supplied then
      for required in [``FourColor.SphericalSixStarSupply.supply_of_twelve,
        ``FourColor.GeometricMatchedWheel.occurrence,
        ``FourColor.CoreWheelEntry.triple,
        ``FourColor.CoreQuotientDegreeDrop.three_neighbours,
        ``FourColor.CoreWheelEntry.supplied_low,
        ``FourColor.CoreWheelRemote.original_sphere,
        ``FourColor.CoreQuotientUpperDegree.wheel,
        ``FourColor.JointWheelCarrierPlanar.planar_and_faithful,
        ``FourColor.JointWheelQuotient.strict_darts,
        ``FourColor.JointWheelReconstruction.reconstruct,
        ``FourColor.JointWheelReconstruction.reconstruct_unchanged] do
        unless seen.contains required do
          throwError m!"Missing native supplier, complete witness or quotient \
            degree consumer: {required}"
    if root == ``FourColor.CoreWheelEntrySource.original_alternative then
      unless seen.contains ``FourColor.NativeFivePortSourceColouring.colourable_of_unfilled do
        throwError "The alternative does not consume the independently \
          coloured five-cut source branch"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Original wheel entry: {roots.length} roots; {all.toList.length} declarations. \
    Standard axioms only. Original five/six geometry supplies either its independent \
    five-cut colouring or a strict planar wheel carrier whose exact simple quotient \
    has a low fringe and retains the twelve-defect budget and complete reconstruction. \
    Native digon normalization, degree-three continuation and universal colouring remain open."
