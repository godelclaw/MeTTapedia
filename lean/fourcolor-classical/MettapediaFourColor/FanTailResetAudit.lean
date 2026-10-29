import MettapediaFourColor.FanTailResetNative
import Lean.Util.CollectAxioms

/-!
# Dependency audit for the shared fan-tail repair

The generic law must use actual component choices, boundary separation and
one common reconstruction. Native examples supply their own geometry and
physical histories. No original repair certificate or completed Four Colour
theorem may enter either account. This branch earns no catalogue credit.
-/

open Lean Elab Command FourColor

run_cmd do
  let env ← getEnv
  let core : List (Name × List Name) := [
    (``FanTailResetReconstruction.reconstruct,
      [``FanHatTransitionRepair.path, ``FanHatTransitionRepair.left_hat,
        ``FanHatTransitionRepair.right_hat, ``PairedFanReconstruction.fill_general]),
    (``FanTailResetRepair.selected_iff_component,
      [``FanTailResetRepair.bits, ``SimpleGraph.KempeComponentChoices.selected]),
    (``FanTailResetRepair.prepared_eq_switch,
      [``FanTailResetRepair.selected_iff_component]),
    (``FanTailResetRepair.not_direct, [``PairedFanReconstruction.target]),
    (``FanTailResetRepair.repair,
      [``SimpleGraph.KempeComponentChoices.physical,
        ``FanTailResetRepair.reconstruct, ``FanTailResetReconstruction.reconstruct]),
    (``FanTailResetRepair.repair_one,
      [``FanTailResetRepair.prepared_eq_switch, ``FanTailResetRepair.reconstruct,
        ``SimpleGraph.Coloring.mem_kempeComponentSet_of_adj,
        ``Mettapedia.GraphTheory.FourColor.KempeChainCertificate.Step.switch])]
  let native : List (Name × List Name) := [
    (``FanTailResetNative.Nine.native_planar, []),
    (``FanTailResetNative.Nine.prescribed_degrees, []),
    (``FanTailResetNative.Nine.residual_degrees, []),
    (``FanTailResetNative.Nine.source_history,
      [``SimpleGraph.Coloring.swap_apply_of_chain]),
    (``FanTailResetNative.Nine.no_direct, [``FanTailResetRepair.not_direct]),
    (``FanTailResetNative.Nine.native_repair,
      [``FanTailResetNative.Nine.iso, ``FanTailResetNative.Nine.source_history,
        ``FanTailResetRepair.repair_one, ``FanTailResetNative.Nine.collar,
        ``FanTailResetNative.Nine.at_left, ``KempeBoundaryOrder.of_collar]),
    (``FanTailResetNative.Eleven.native_planar, []),
    (``FanTailResetNative.Eleven.prescribed_degrees, []),
    (``FanTailResetNative.Eleven.residual_degrees, []),
    (``FanTailResetNative.Eleven.source_history,
      [``SimpleGraph.Coloring.swap_apply_of_chain]),
    (``FanTailResetNative.Eleven.no_direct, [``FanTailResetRepair.not_direct]),
    (``FanTailResetNative.Eleven.native_repair,
      [``FanTailResetNative.Eleven.iso, ``FanTailResetNative.Eleven.source_history,
        ``FanTailResetRepair.repair_one, ``FanTailResetNative.Eleven.collar,
        ``FanTailResetNative.Eleven.at_left, ``KempeBoundaryOrder.of_collar])]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.Bulk,
    `FourColor.fourColorTheorem, `FourColor.reducible_all, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.WheelComplete,
    `FourColor.SkeletonComplete, `FourColor.FanComplete,
    `FourColor.ReferenceFanSevenExclusion, `FourColor.WheelRepairData,
    `FourColor.ExceptionalRepairData, `FourColor.FanMixedPairNative,
    `FourColor.FanAllMiddleNative, `FourColor.FanSevenSourceNative,
    `FourColor.FanEndMixedNative, `FourColor.FanConstantFourthNative,
    `FourColor.FanAllMiddleRepair, `FourColor.FanSevenSourceRepair]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut all : NameSet := {}
  for (root, required) in core ++ native do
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
        if core.any (fun pair => pair.1 == root) &&
            (`FourColor.FanTailResetNative).isPrefixOf name then
          throwError m!"Generic repair depends on a native fixture: {root}; {name}"
        if let some info := env.find? name then
          todo := info.getUsedConstantsAsSet.toList ++ todo
    for name in required do
      unless seen.contains name do
        throwError m!"Missing load-bearing dependency in {root}: {name}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Fan tail reset: {core.length} generic roots, {native.length} native roots; \
    {all.toList.length} declarations; actual shared components and physical histories, \
    unbounded suffix reconstruction, two supplied native consumers, \
    zero original repair certificates, standard axioms; no new coverage credit."
