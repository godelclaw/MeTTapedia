import MettapediaFourColor.FanAllMiddleNative
import Lean.Util.CollectAxioms

open Lean Elab Command FourColor

run_cmd do
  let env ← getEnv
  let contracts : List (Name × List Name) := [
    (``KempeComplementaryTransport.support, []),
    (``KempeComplementaryTransport.pairIso, []),
    (``KempeComplementaryTransport.component, []),
    (``KempeComplementaryTransport.membership,
      [``KempeComplementaryTransport.component, ``KempeComplementaryTransport.pairIso]),
    (``FanAllMiddleRepair.repair,
      [``FacialComponentBoundary.Collar.complementary,
        ``SimpleGraph.Coloring.swapOnKempeComponent,
        ``KempeComplementaryTransport.membership,
        ``KempeComplementaryTransport.component,
        ``PairedFanReconstruction.fill_general,
        ``PairedFanReconstruction.reconstruct_iff]),
    (``FanAllMiddleNative.Pole.native_planar, []),
    (``FanAllMiddleNative.Pole.cone_planar, []),
    (``FanAllMiddleNative.Pole.core_degrees, []),
    (``FanAllMiddleNative.Pole.collar, []),
    (``FanAllMiddleNative.Pole.iso, []),
    (``FanAllMiddleNative.Pole.consumer,
      [``FanAllMiddleRepair.repair, ``FanAllMiddleNative.Pole.collar,
        ``FanAllMiddleNative.Pole.cone_planar, ``FanAllMiddleNative.Pole.iso]),
    (``FanAllMiddleNative.large_consumer,
      [``FanAllMiddleRepair.repair, ``FanMixedPairNative.collar,
        ``FanMixedPairNative.cone_planar, ``FanMixedPairNative.iso])]
  let forbidden := [`sorryAx, `Lean.ofReduceBool,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.WheelComplete, `FourColor.SkeletonComplete,
    `FourColor.FanMixedPairRepair.repair, `FourColor.reducible_all,
    `FourColor.reducibility, `FourColor.coversRec,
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
  logInfo m!"All-middle degree-seven repair: {contracts.length} roots; \
    {all.toList.length} declarations; actual component histories, geometric \
    separation, complete exterior witnesses, zero original certificates, standard axioms."
