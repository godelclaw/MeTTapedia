import MettapediaFourColor.NativeTightEightCutGeometry
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [
    ``FourColor.BalancedFiveShore.matching,
    ``FourColor.BalancedFiveShore.port_unique,
    ``FourColor.BalancedFiveShore.shore_lower,
    ``FourColor.BalancedFiveShore.boundaries,
    ``FourColor.BalancedFiveShore.patch_geometry,
    ``FourColor.BalancedFiveShore.interior_cycle,
    ``FourColor.BalancedFiveShore.boundary_lower,
    ``FourColor.BalancedFivePeeling.port_budget,
    ``FourColor.BalancedFivePeeling.ten_geometry,
    ``FourColor.BalancedFivePeeling.interior_count,
    ``FourColor.BalancedFivePeeling.inward,
    ``FourColor.BalancedFivePeeling.size_mod_ten,
    ``FourColor.BalancedFivePorts.nonadjacent,
    ``FourColor.FiveCyclePortExclusion.no_crossing,
    ``FourColor.NativeDualFaceCycle.vertex_injective,
    ``FourColor.NativeDualFaceCycle.injective,
    ``FourColor.NativeDualFaceCycle.next,
    ``FourColor.NativeDualFaceCycle.adjacent,
    ``FourColor.NativeOctavalentExactBudget.perimeter,
    ``FourColor.NativeOctavalentFivePeeling.joint_budget,
    ``FourColor.NativeOctavalentFivePeeling.size_mod_ten,
    ``FourColor.NativeOctavalentFivePeeling.nonadjacent,
    ``FourColor.NativeOctavalentFivePurity.no_touched_pentagon,
    ``FourColor.NativeOctavalentFivePurity.core_not_touched,
    ``FourColor.NativeInducedFiveCut.exists_cyclic_cut_of_cyclic_five,
    ``FourColor.NativeMinimumFiveFilling.filling_of_shore,
    ``FourColor.NativeOctavalentLocalFilling.supplied,
    ``FourColor.NativeTightEightCutGeometry.five_filling]
  let forbidden := [`sorryAx, `Lean.ofReduceBool,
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
    `FourColor.NativeFiveSixDual.cyclic_five,
    `Mettapedia.GraphTheory.FourColor.L0TwoFaceMinimumRepair,
    `Mettapedia.GraphTheory.FourColor.L0NativeTwoFaceRepair]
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
    if root == ``FourColor.NativeOctavalentLocalFilling.supplied then
      for required in [
        ``FourColor.NativeInducedFiveCut.exists_cyclic_cut_of_cyclic_five,
        ``FourColor.NativeMinimumFiveFilling.filling_of_shore,
        ``FourColor.NativeOctavalentFivePurity.core_not_touched,
        ``FourColor.BalancedFivePeeling.size_mod_ten,
        ``FourColor.BalancedFivePorts.nonadjacent,
        ``FourColor.NativeDualFaceCycle.injective,
        ``FourColor.FiveCyclePortExclusion.no_crossing,
        ``FourColor.NativeOctavalentExactBudget.perimeter] do
        unless seen.contains required do
          throwError m!"Missing actual local-filling dependency: {required}"
    if root == ``FourColor.NativeTightEightCutGeometry.five_filling then
      for required in [``FourColor.NativeSimpleRealization.sphere,
        ``FourColor.NativeTightEarBatch.neighbour_degree,
        ``FourColor.NativeOctavalentLocalFilling.supplied] do
        unless seen.contains required do
          throwError m!"Missing actual four-ear filling consumer: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Native octavalent local filling: {roots.length} roots; \
    {all.toList.length} declarations. Standard axioms only. Actual \
    joint cut budgets supply strict ten-vertex peeling and independent \
    ports. Nonterminal cuts avoid pentagons and the exceptional face. \
    Every induced source five-cycle through the degree-eight core has \
    an actual degree-five filling, including the four-ear source. Full \
    matched-wheel recognition and colouring continuation remain open."
