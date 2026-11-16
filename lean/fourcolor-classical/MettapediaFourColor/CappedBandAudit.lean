import MettapediaFourColor.CappedBandNativeConsumers
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.IndexedTriangularDisk.Cap.outer_count,
    ``FourColor.IndexedTriangularDisk.Cap.boundary_iff,
    ``FourColor.IndexedTriangularDisk.Cap.reindex,
    ``FourColor.IndexedTriangularDisk.Cap.noFixed,
    ``FourColor.IndexedTriangularDisk.Cap.period,
    ``FourColor.IndexedTriangularDisk.ofBoundary,
    ``FourColor.CappedBand.row_injective,
    ``FourColor.CappedBand.flip_flip,
    ``FourColor.CappedBand.reverse_source_target,
    ``FourColor.CappedBand.no_self_loops,
    ``FourColor.CappedBand.native_face,
    ``FourColor.CappedBand.cap_balance,
    ``FourColor.CappedBand.euler,
    ``FourColor.CappedBand.component_count,
    ``FourColor.CappedBand.covered,
    ``FourColor.CappedBand.geometry,
    ``FourColor.CappedBand.bandHom,
    ``FourColor.CappedBand.hom,
    ``FourColor.CappedBand.cap_colour,
    ``FourColor.CappedBand.exact_dart_drop,
    ``FourColor.CappedBand.strict_darts,
    ``FourColor.CappedBandTwist.twisted,
    ``FourColor.CappedBandTwist.target_geometry,
    ``FourColor.CappedBandTwist.map_row,
    ``FourColor.CappedBandTwist.hom,
    ``FourColor.CappedBandTwist.colouring,
    ``FourColor.CappedBandTwist.cap_colour,
    ``FourColor.CappedBandTwist.exact_dart_drop,
    ``FourColor.CappedBandTwist.strict_darts,
    ``FourColor.PentagonalWheelDisk.geometry,
    ``FourColor.PentagonalWheelDisk.cap,
    ``FourColor.PentagonalWheelDisk.backwards,
    ``FourColor.IcosahedralDisk.geometry,
    ``FourColor.IcosahedralDisk.cap,
    ``FourColor.IcosahedralDisk.backwards,
    ``FourColor.CappedBandNativeConsumers.Wheels.geometry,
    ``FourColor.CappedBandNativeConsumers.Wheels.pair_geometry,
    ``FourColor.CappedBandNativeConsumers.Wheels.pairLift,
    ``FourColor.CappedBandNativeConsumers.Wheels.pair_cap_fixed,
    ``FourColor.CappedBandNativeConsumers.Wheels.pair_strict,
    ``FourColor.CappedBandNativeConsumers.Asymmetric.geometry,
    ``FourColor.CappedBandNativeConsumers.Asymmetric.pair_geometry,
    ``FourColor.CappedBandNativeConsumers.Asymmetric.pairLift,
    ``FourColor.CappedBandNativeConsumers.Asymmetric.pair_cap_fixed,
    ``FourColor.CappedBandNativeConsumers.Asymmetric.pair_strict]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.Bulk,
    `FourColor.Present, `FourColor.Configurations,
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
  logInfo m!"Native capped band and compensated twist: {roots.length} roots; {all.toList.length} declarations."
