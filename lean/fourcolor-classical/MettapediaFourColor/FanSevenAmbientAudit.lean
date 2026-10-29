import MettapediaFourColor.FanSevenMinimalModel
import Lean.Util.CollectAxioms

open Lean Elab Command FourColor

run_cmd do
  let env ← getEnv
  let contracts : List (Name × List Name) := [
    (``FanSevenNativePorts.port_ne_hub, []),
    (``FanSevenNativePorts.port_ne_inner, [``WheelHatReading.hat_ne_petal]),
    (``FanSevenNativePorts.port_injective,
      [``WheelHatReading.hat_injective, ``EvenWheelBoundaryReading.petal_injective]),
    (``FanSevenNativePorts.hat_step, [``RotationStarArc.consecutive]),
    (``FanSevenNativePorts.five_neighbors,
      [``FacialStarCompletion.covers, ``FanSevenNativePorts.fiveRow_reading]),
    (``FanSevenNativePorts.edges, [``FanSevenNativePorts.hat_step]),
    (``FanSevenAmbientModel.evaluate_injective, []),
    (``FanSevenAmbientModel.evaluate_surjective, []),
    (``FanSevenAmbientModel.petal_exterior, [``FanSevenNativePorts.five_neighbors]),
    (``FanSevenAmbientModel.iso,
      [``FanSevenAmbientModel.petal_exterior, ``EvenWheelBoundaryReading.petal_edge_iff]),
    (``FanSevenMinimalModel.room, [``EvenWheelHatPaths.minimum_degree]),
    (``FanSevenMinimalModel.port_injective,
      [``FanSevenNativePorts.port_injective, ``ExceptionalCoreInduced.four_cycle_chord]),
    (``FanSevenMinimalModel.independent,
      [``FanSevenHatIndependence.selected_independent]),
    (``FanSevenMinimalModel.edges, [``FanSevenNativePorts.edges]),
    (``FanSevenMinimalModel.iso,
      [``FanSevenAmbientModel.iso, ``MinimalExceptionalEmbedding.triangle_facial]),
    (``FanSevenMinimalModel.iso_exterior, []),
    (``FanSevenMinimalModel.iso_hub, [])]
  let forbidden := [`sorryAx, `Lean.ofReduceBool,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.WheelComplete, `FourColor.SkeletonComplete,
    `FourColor.reducible_all, `FourColor.reducibility, `FourColor.coversRec,
    `FourColor.DiamondProfileData, `FourColor.WheelRepairData,
    `FourColor.ExceptionalRepairData, `FourColor.WheelSeedRepairData,
    `FourColor.FanMixedPairNative, `FourColor.FanAllMiddleNative,
    `FourColor.FanSevenQuotientNative, `FourColor.FanSevenGeometricConsumers]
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
  logInfo m!"Native whole fan model: {contracts.length} roots; \
    {all.toList.length} declarations; exact ports, complete stars and \
    ambient graph, native minimum-degree and short-cycle suppliers, \
    zero original certificates or finite native fixture dependencies, \
    standard axioms."
