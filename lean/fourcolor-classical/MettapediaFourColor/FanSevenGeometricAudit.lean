import MettapediaFourColor.FanSevenGeometricConsumers
import MettapediaFourColor.FanSevenHatIndependence
import Lean.Util.CollectAxioms

open Lean Elab Command FourColor

run_cmd do
  let env ← getEnv
  let contracts : List (Name × List Name) := [
    (``RotationStarBypass.one,
      [``RotationStarArc.reachable, ``RotationStarArc.point_injective]),
    (``RotationStarBypass.two,
      [``RotationStarArc.reachable, ``FacialStarCompletion.pow_pred]),
    (``FanSevenExteriorConnected.hat_cover, []),
    (``FanSevenExteriorConnected.middle_of_facial, []),
    (``FanSevenExteriorConnected.hat_paths,
      [``RotationStarBypass.one, ``RotationStarBypass.two]),
    (``FanSevenExteriorConnected.port_to_root,
      [``FanSevenExteriorConnected.hat_paths]),
    (``FanSevenExteriorConnected.connected,
      [``ConnectedRegionBoundary.connected, ``FanSevenExteriorConnected.port_to_root]),
    (``FanSevenGeometricRepair.outside_connected,
      [``FanSevenExteriorConnected.connected]),
    (``FanSevenGeometricRepair.smaller,
      [``FanSevenGeometricRepair.outside_connected,
        ``FanSevenCarrierRepair.smaller_admissible]),
    (``FanSevenGeometricRepair.reconstruct,
      [``FanSevenGeometricRepair.outside_connected,
        ``FanSevenCarrierRepair.reconstruct, ``FanSevenNativeRepair.repair]),
    (``FanSevenGeometricRepair.exclude_of_reference_minimal,
      [``FanSevenGeometricRepair.smaller, ``FanSevenGeometricRepair.reconstruct,
        ``Hypermap.MinimalCounterExample.minimal]),
    (``FanSevenGeometricConsumers.middle, []),
    (``FanSevenGeometricConsumers.outside_connected,
      [``FanSevenExteriorConnected.connected, ``FanSevenGeometricConsumers.middle]),
    (``FanSevenGeometricConsumers.smaller,
      [``FanSevenGeometricRepair.smaller, ``FanSevenGeometricConsumers.middle]),
    (``FanSevenGeometricConsumers.consumer,
      [``FanSevenGeometricRepair.reconstruct, ``FanMixedPairNative.iso]),
    (``FanSevenGeometricConsumers.initial_consumer,
      [``FanSevenGeometricConsumers.consumer, ``FanSevenQuotient.sourceOfExterior,
        ``QuotientDartFieldLift.proper]),
    (``MinimalExceptionalEmbedding.triangle_facial, []),
    (``FanSevenHatIndependence.selected_independent,
      [``InducedFiveCycleFilling.common_neighbor])]
  let forbidden := [`sorryAx, `Lean.ofReduceBool,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.WheelComplete, `FourColor.SkeletonComplete,
    `FourColor.reducible_all, `FourColor.reducibility, `FourColor.coversRec,
    `FourColor.FanMajorityBranch.repair,
    `FourColor.FanMajorityBranch.colourable_of_observation,
    `FourColor.FanMajorityBranch.colourable_of_planar_disk,
    `FourColor.FanSingleHatRepair.reconstruct,
    `FourColor.DiamondProfileData, `FourColor.WheelRepairData,
    `FourColor.ExceptionalRepairData, `FourColor.WheelSeedRepairData,
    ``KempeBoundaryOrder.of_collar,
    ``FanAllMiddleRepair.repair, ``FanMixedPairRepair.repair,
    ``FanReflectedMixedRepair.repair, ``FanConstantFourthRepair.repair,
    ``FanSevenSourceRepair.repair, ``FanSevenSourceRepair.normalized,
    `FourColor.FanSevenSourceNative, `FourColor.FanConstantFourthNative,
    ``FanMixedPairNative.collar, ``FanMixedPairNative.coneStars,
    ``FanMixedPairNative.coneRows, ``FanMixedPairNative.coneRotation,
    ``FanMixedPairNative.cone_cyclic, ``FanMixedPairNative.cone_connected,
    ``FanMixedPairNative.cone_triangular, ``FanMixedPairNative.cone_planar,
    ``FanSevenQuotientNative.nativeTour, ``FanSevenQuotientNative.tour,
    ``FanSevenQuotientNative.tour_checks, ``FanSevenQuotientNative.tour_covers,
    ``FanSevenQuotientNative.outside_connected, ``FanSevenQuotientNative.smaller,
    ``FanSevenQuotientNative.consumer, ``FanSevenQuotientNative.initial_consumer]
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
  logInfo m!"Geometric fan reduction: {contracts.length} roots; \
    {all.toList.length} declarations; exposed star paths supply the whole \
    complement, actual smaller planar carrier and strict darts, shared \
    physical reconstruction and reference minimality, zero original \
    certificates, zero cone or exterior-tour dependencies, standard axioms."
