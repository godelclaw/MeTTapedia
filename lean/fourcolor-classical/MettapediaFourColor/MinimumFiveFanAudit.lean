import MettapediaFourColor.IntrinsicFanAssembly
import MettapediaFourColor.AntiprismReductionSize
import MettapediaFourColor.FiniteCylinder
import MettapediaFourColor.IsolatedPentagonObstruction
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.FanHoleSite.Site.transport,
    ``FourColor.FanHoleSite.Site.transport_contribution,
    ``FourColor.FanHoleBatch.remaining_independent,
    ``FourColor.FanHoleBatch.remaining_cancel,
    ``FourColor.FanHoleBatch.output_exists,
    ``FourColor.FanHoleBatch.Output.strict_darts,
    ``FourColor.FanHoleBatch.four_colourable,
    ``FourColor.AntiprismDarts.geometry,
    ``FourColor.AntiprismDarts.simple,
    ``FourColor.AntiprismDarts.atomic,
    ``FourColor.AntiprismDarts.alternating_cancel,
    ``FourColor.FiniteAntiprism.minimum_five,
    ``FourColor.FiniteAntiprism.mark_alternates,
    ``FourColor.FiniteAntiprism.supplied_output,
    ``FourColor.FiniteAntiprism.supplied_strict_reduction,
    ``FourColor.FiniteAntiprism.four_colourable,
    ``FourColor.FiniteAntiprism.unbounded_minimum_five,
    ``FourColor.FiniteAntiprism.selected_count,
    ``FourColor.FiniteAntiprism.supplied_exact_reduction,
    ``FourColor.FiniteAntiprism.unbounded_simultaneous_supply,
    ``FourColor.IntrinsicFanAssembly.four_colourable,
    ``FourColor.IntrinsicFanAssembly.supplied_native_cut,
    ``FourColor.IntrinsicFanAssembly.includes_eulerian,
    ``FourColor.IntrinsicFanAssembly.antiprism_recognized,
    ``FourColor.IntrinsicFanAssembly.antiprism_not_eulerian_recognized,
    ``FourColor.OddAntiprism.footprint_injective,
    ``FourColor.OddAntiprism.joint_vertex_partition,
    ``FourColor.OddAntiprism.independent,
    ``FourColor.OddAntiprism.cancel,
    ``FourColor.OddAntiprism.supplied_exact_reduction,
    ``FourColor.FiniteAntiprism.all_four_colourable,
    ``FourColor.FiniteAntiprism.icosahedron_four_colourable,
    ``FourColor.FiniteAntiprism.not_eulerian_recognized,
    ``FourColor.IntrinsicFanAssembly.all_antiprism_recognized,
    ``FourColor.CylinderDarts.geometry,
    ``FourColor.CylinderDarts.simple,
    ``FourColor.CylinderDarts.row_degree,
    ``FourColor.CylinderDarts.topSite_contribution,
    ``FourColor.CylinderDarts.bottomSite_contribution,
    ``FourColor.FiniteCylinder.sphere,
    ``FourColor.FiniteCylinder.minimum_five,
    ``FourColor.FiniteCylinder.independent,
    ``FourColor.FiniteCylinder.cancel,
    ``FourColor.FiniteCylinder.four_colourable,
    ``FourColor.FiniteCylinder.exact_reduction,
    ``FourColor.FiniteCylinder.unbounded_supplied_reduction,
    ``FourColor.IsolatedPentagonObstruction.no_nonempty_pentagonal_cancellation]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.Bulk, `FourColor.Present, `FourColor.Configurations,
    `FourColor.theConfig, `FourColor.theRedpart, `FourColor.Discharge,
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
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Supplied joint minimum-five reductions, intrinsic assembly and isolated-defect obstruction: {roots.length} roots; {all.toList.length} declarations."
