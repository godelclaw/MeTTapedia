import MettapediaFourColor.FanInnerHatNative
import Lean.Util.CollectAxioms

/-!
# Dependency audit for the shared inner-hat phase

The generic phase retains whole current components and reconstructs the
entire paired fan. Both native consumers supply their geometry and the
common exterior component. This branch earns no coverage credit.
-/

open Lean Elab Command FourColor

run_cmd do
  let env ← getEnv
  let core : List (Name × List Name) := [
    (``FanInnerHatRepair.isolated, [``KempeBoundaryOrder.Separation]),
    (``FanInnerHatRepair.selected_iff, [``FanInnerHatRepair.isolated]),
    (``FanInnerHatRepair.unchanged, [``FanInnerHatRepair.selected_iff]),
    (``FanInnerHatRepair.not_direct, [``PairedFanReconstruction.target]),
    (``FanInnerHatRepair.reconstruct,
      [``PairedFanReconstruction.fill_general, ``FanInnerHatRepair.selected_iff]),
    (``FanInnerHatRepair.repair,
      [``SimpleGraph.KempeComponentChoices.physical,
        ``FanInnerHatRepair.reconstruct, ``FanInnerHatRepair.isolated])]
  let native : List (Name × List Name) := [
    (``FanInnerHatNative.Nine.native_planar, []),
    (``FanInnerHatNative.Nine.prescribed_degrees, []),
    (``FanInnerHatNative.Nine.residual_degrees, []),
    (``FanInnerHatNative.Nine.joined, [``SimpleGraph.Coloring.mem_kempeComponentSet_of_adj]),
    (``FanInnerHatNative.Nine.no_direct, [``FanInnerHatRepair.not_direct]),
    (``FanInnerHatNative.Nine.native_repair,
      [``FanInnerHatRepair.repair, ``FanInnerHatNative.Nine.iso,
        ``FanInnerHatNative.Nine.joined, ``KempeBoundaryOrder.of_collar,
        ``FanInnerHatNative.Nine.collar]),
    (``FanInnerHatNative.Eleven.native_planar, []),
    (``FanInnerHatNative.Eleven.prescribed_degrees, []),
    (``FanInnerHatNative.Eleven.residual_degrees, []),
    (``FanInnerHatNative.Eleven.joined, [``SimpleGraph.Coloring.mem_kempeComponentSet_of_adj]),
    (``FanInnerHatNative.Eleven.no_direct, [``FanInnerHatRepair.not_direct]),
    (``FanInnerHatNative.Eleven.native_repair,
      [``FanInnerHatRepair.repair, ``FanInnerHatNative.Eleven.iso,
        ``FanInnerHatNative.Eleven.joined, ``KempeBoundaryOrder.of_collar,
        ``FanInnerHatNative.Eleven.collar])]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.Bulk,
    `FourColor.fourColorTheorem, `FourColor.reducible_all, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.WheelComplete,
    `FourColor.SkeletonComplete, `FourColor.FanComplete,
    `FourColor.ReferenceFanSevenExclusion, `FourColor.WheelRepairData,
    `FourColor.ExceptionalRepairData, `FourColor.FanMixedPairNative,
    `FourColor.FanAllMiddleNative, `FourColor.FanSevenSourceNative,
    `FourColor.FanEndMixedNative, `FourColor.FanConstantFourthNative,
    `FourColor.FanAllMiddleRepair, `FourColor.FanSevenSourceRepair,
    `FourColor.FanTailResetNative, `FourColor.FanTailResetRepair.repair,
    `FourColor.FanTailResetRepair.repair_one]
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
            (`FourColor.FanInnerHatNative).isPrefixOf name then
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
  logInfo m!"Fan inner hats: {core.length} generic roots, {native.length} native roots; \
    {all.toList.length} declarations; actual common component and whole shared phase, \
    unbounded fan reconstruction, two supplied native consumers, \
    zero original repair certificates, standard axioms; no new coverage credit."
