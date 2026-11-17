import MettapediaFourColor.NativeTightEarBatch
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [
    ``FourColor.NativeEarBatch.identity,
    ``FourColor.NativeEarBatch.lift_card,
    ``FourColor.NativeEarBatch.lift_neighbour_count,
    ``FourColor.NativeEarBatch.prepend,
    ``FourColor.NativeEarBatch.supplied,
    ``FourColor.NativeEarBatch.strict,
    ``FourColor.NativeEarConnectorReading.other_connector,
    ``FourColor.NativeEarConnectorReading.shared_of_two,
    ``FourColor.NativeEarConnectorReading.neighbour_count,
    ``FourColor.NativeTightEarBatch.supplied,
    ``FourColor.NativeTightEarBatch.core_degree,
    ``FourColor.NativeTightEarBatch.outside_degrees,
    ``FourColor.NativeTightEarBatch.neighbour_degree,
    ``FourColor.NativeTightEarBatch.core_injective,
    ``FourColor.NativeTightEarBatch.odd_exact,
    ``FourColor.NativeTightEarBatch.no_low_fringe,
    ``FourColor.NativeTightEarBatch.reduction]
  let forbidden := [`sorryAx, `Lean.ofReduceBool,
    `FourColor.NativeCoreCurvature.supplied_low,
    `FourColor.CoreFringeCurvature.supplied_low,
    `FourColor.CoreFringeCurvature.spherical_supplier,
    `FourColor.Bulk, `FourColor.Present, `FourColor.Configurations,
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
    if root == ``FourColor.NativeTightEarBatch.reduction then
      for required in [
        ``FourColor.NativeEarBatch.supplied,
        ``FourColor.NativeEarBatch.prepend,
        ``FourColor.NativeThreeStar.sphere_reduced,
        ``FourColor.NativeThreeStar.degree_loss,
        ``FourColor.NativeThreeStar.dart_count,
        ``FourColor.NativeThreeStar.reconstruct,
        ``FourColor.NativeEarConnectorReading.other_connector,
        ``FourColor.NativeTightEarPacking.partition,
        ``FourColor.NativeTightEarInterface.supplied,
        ``FourColor.NativeTightEarBatch.odd_exact,
        ``FourColor.NativeTightEarBatch.no_low_fringe] do
        unless seen.contains required do
          throwError m!"Missing actual joint ear deletion dependency: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Native independent-ear batch: {roots.length} roots; \
    {all.toList.length} declarations. Standard axioms only. Geometry supplies \
    deletion of an arbitrary finite independent ear family, with exact degree \
    accounts, actual dart descent and complete shared reconstruction. Tight \
    packing supplies the even all-five wheel degree profile. Its output has \
    no low fringe and odd count twice the ear count plus six; further native \
    wheel quotient supply is not claimed."
