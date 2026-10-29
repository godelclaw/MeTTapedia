import MettapediaFourColor.FanSevenQuotientNative
import Lean.Util.CollectAxioms

open Lean Elab Command FourColor

run_cmd do
  let env ← getEnv
  let contracts : List (Name × List Name) := [
    (``FanSevenQuotient.exteriorColor, [``SingleClusterQuotient.quotient_eq]),
    (``FanSevenQuotient.source_hat, []),
    (``FanSevenQuotient.source_other, [``FanSevenQuotient.contact]),
    (``FanSevenQuotient.sourceOfExterior, [``SingleClusterQuotient.colouringOfField]),
    (``FanSevenQuotient.sourceOfExterior_readback,
      [``SingleClusterQuotient.colourValue_quotient]),
    (``FanSevenQuotient.cluster_connected, []),
    (``FanSevenQuotient.strict_darts, [``QuotientDartGeometry.strict_darts]),
    (``FanSevenQuotient.reconstruct,
      [``FanSevenNativeRepair.repair, ``FanSevenQuotient.source_other,
        ``FanSevenQuotient.source_hat]),
    (``FanSevenCarrierRepair.planar_and_faithful,
      [``SingleClusterCarrier.planar_and_faithful, ``FanSevenQuotient.cluster_connected]),
    (``FanSevenCarrierRepair.smaller_admissible,
      [``FanSevenCarrierRepair.planar_and_faithful, ``FanSevenQuotient.strict_darts,
        ``QuotientDartGeometry.loopless, ``QuotientDartGeometry.dual_precubic]),
    (``FanSevenCarrierRepair.reconstruct,
      [``FanSevenQuotient.reconstruct, ``QuotientDartColoring.coloring,
        ``SingleClusterCarrier.label_surjective]),
    (``FanSevenQuotientNative.outside_connected,
      [``IndependentVertexDeletion.list_reaches, ``FanSevenQuotientNative.tour_covers]),
    (``FanSevenQuotientNative.smaller,
      [``FanSevenCarrierRepair.smaller_admissible, ``FanSevenQuotientNative.outside_connected]),
    (``FanSevenQuotientNative.retained_darts, []),
    (``FanSevenQuotientNative.original_darts, []),
    (``FanSevenQuotientNative.source_vertices, []),
    (``FanSevenQuotientNative.consumer, [``FanSevenCarrierRepair.reconstruct]),
    (``FanSevenQuotientNative.initialCarrier_proper,
      [``QuotientDartFieldLift.proper, ``FanSevenQuotient.sourceOfExterior]),
    (``FanSevenQuotientNative.initial_consumer,
      [``FanSevenQuotientNative.consumer, ``FanSevenQuotient.sourceOfExterior_readback,
        ``SingleClusterCarrier.label_surjective])]
  let forbidden := [`sorryAx, `Lean.ofReduceBool,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.WheelComplete, `FourColor.SkeletonComplete,
    `FourColor.FanMajorityBranch.repair,
    `FourColor.FanMajorityBranch.colourable_of_observation,
    `FourColor.FanMajorityBranch.colourable_of_planar_disk,
    `FourColor.FanSingleHatRepair.reconstruct,
    `FourColor.reducible_all, `FourColor.reducibility, `FourColor.coversRec,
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
    ``FanMixedPairNative.cone_triangular, ``FanMixedPairNative.cone_planar]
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
  logInfo m!"Literal fan quotient: {contracts.length} roots; \
    {all.toList.length} declarations; actual planar smaller carrier, strict \
    darts, arbitrary complete source and physical reconstruction, zero \
    original certificates, zero cone dependencies, standard axioms."
