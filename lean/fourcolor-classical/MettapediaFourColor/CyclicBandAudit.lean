import MettapediaFourColor.CyclicBandContext
import MettapediaFourColor.FlatTransportDefect
import MettapediaFourColor.FiveCylinderAllRows
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.CyclicBandFold.step,
    ``FourColor.CyclicBandFold.mapped_rel,
    ``FourColor.CyclicBandFold.hom,
    ``FourColor.CyclicBandFold.first_fixed,
    ``FourColor.CyclicBandFold.last_fixed,
    ``FourColor.CyclicBandFold.colouring,
    ``FourColor.CyclicBandContext.hom,
    ``FourColor.CyclicBandContext.colouring,
    ``FourColor.CyclicBandContext.exterior,
    ``FourColor.FlatDartTransport.commute_at,
    ``FourColor.FlatDartTransport.row_transport,
    ``FourColor.FlatDartTransport.period_transport,
    ``FourColor.FlatDartTransport.return_iff,
    ``FourColor.FlatTransportDefect.star_reached,
    ``FourColor.FlatTransportDefect.neighbour_reached,
    ``FourColor.FlatTransportDefect.defect_encounter,
    ``FourColor.FlatTransportDefect.first_defect,
    ``FourColor.CyclicBandNativeFold.face_adj,
    ``FourColor.CyclicBandNativeFold.image_edge,
    ``FourColor.CyclicBandNativeFold.hom,
    ``FourColor.CyclicBandNativeFold.colouring,
    ``FourColor.CyclicBandNativeFold.exact_dart_drop,
    ``FourColor.CyclicBandNativeFold.strict_darts,
    ``FourColor.CyclicBandNativeFold.degrees_five_six,
    ``FourColor.CyclicBandNativeFold.first_colour,
    ``FourColor.CyclicBandNativeFold.last_colour,
    ``FourColor.CylinderAntiprismBridge.source_read,
    ``FourColor.CylinderAntiprismBridge.target_read,
    ``FourColor.CylinderAntiprismBridge.even_rows_four_colourable,
    ``FourColor.FiveCylinder.all_rows_colourable,
    ``FourColor.FiveCylinder.simple_at,
    ``FourColor.FiveCylinder.all_rows_polygon_reduction]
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
  logInfo m!"Cyclic band reconstruction: {roots.length} roots; {all.toList.length} declarations."
