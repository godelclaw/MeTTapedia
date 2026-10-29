import MettapediaFourColor.FanMixedPairNative
import Lean.Util.CollectAxioms

open Lean Elab Command FourColor

run_cmd do
  let env ← getEnv
  let contracts : List (Name × List Name) := [
    (``FanEndMixedReconstruction.prepend_path, []),
    (``FanEndMixedReconstruction.reconstruct_end,
      [``FanEndMixedReconstruction.prepend_path, ``FanDominoRepair.reconstruct]),
    (``FanEndMixedReconstruction.path, []),
    (``FanEndMixedReconstruction.reconstruct,
      [``FanEndMixedReconstruction.path, ``PairedFanReconstruction.fill_general]),
    (``FanEndMixedReconstruction.exterior, []),

    (``FanMixedPairRepair.repair,
      [``FacialComponentBoundary.Collar.complementary,
        ``PairedFanReconstruction.reconstruct_iff,
        ``SimpleGraph.Coloring.swapOnKempeComponent,
        ``FanEndMixedReconstruction.reconstruct,
        ``FanEndMixedReconstruction.reconstruct_end]),
    (``FanMixedPairNative.native_planar, []),
    (``FanMixedPairNative.cone_planar, []),
    (``FanMixedPairNative.core_degrees, []),
    (``FanMixedPairNative.third_minimum_five, []),
    (``FanMixedPairNative.collar, []),
    (``FanMixedPairNative.iso, []),
    (``FanMixedPairNative.consumer,
      [``FanMixedPairRepair.repair, ``FanMixedPairNative.collar,
        ``FanMixedPairNative.cone_planar, ``FanMixedPairNative.iso])]
  let forbidden := [`sorryAx, `Lean.ofReduceBool,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.WheelComplete, `FourColor.SkeletonComplete,
    `FourColor.reducible_all, `FourColor.reducibility, `FourColor.coversRec,
    `FourColor.DiamondProfileData, `FourColor.WheelRepairData,
    `FourColor.ExceptionalRepairData, `FourColor.WheelSeedRepairData]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut all : NameSet := {}
  for (root, required) in contracts do
    let mut todo := [root]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let name := todo.head!
      todo := todo.tail!
      if !seen.contains name then
        seen := seen.insert name
        all := all.insert name
        let certificate := match name with
          | .str stem "reducible" => stem.toString.startsWith "FourColor.Bulk.Cfg" ||
              stem.toString.startsWith "FourColor.Bulk.Hyb"
          | _ => false
        if certificate || forbidden.any (·.isPrefixOf name) then
          throwError m!"Forbidden dependency in {root}: {name}"
        if let some info := env.find? name then
          todo := info.getUsedConstantsAsSet.toList ++ todo
    for name in required do
      unless seen.contains name do
        throwError m!"Missing load-bearing dependency in {root}: {name}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Adaptive mixed fan repair: {contracts.length} roots; \
    {all.toList.length} declarations; actual component histories, geometric \
    separation, complete exterior witnesses, zero original certificates, standard axioms."
