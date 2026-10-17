import Mettapedia.GraphTheory.FourColor.L0TwoFaceMinimumRepair
import Mettapedia.GraphTheory.FourColor.L0MinimumGraphPathAudit
import Lean.Util.CollectAxioms

/-! Audit the actual two-face source repair, its complete field and
whole-history transport, and its independent class-minimum consumer.
Cyclic-five connectivity remains an explicit source hypothesis. -/

open Lean Elab Command
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let roots : List (Name × List Name) := [
    (``RotationGraphKempeTransport.adjacencyIso,[]),
    (``RotationGraphKempeTransport.bicoloredIso,[``RotationGraphKempeTransport.adjacencyIso]),
    (``RotationGraphKempeTransport.component_mem,[``RotationGraphKempeTransport.bicoloredIso]),
    (``RotationGraphKempeTransport.separates,[``GoertzelV24RotationSystemPrimalFaceTransport.graphFaceEquiv_dartOrbitFace]),
    (``RotationGraphKempeTransport.component_boundary,[``RotationGraphKempeTransport.component_mem,``RotationGraphKempeTransport.separates]),
    (``RotationGraphKempeTransport.map_class,[``RotationSystemExactTransport.mapClass]),
    (``RotationGraphKempeTransport.two_sided,[``RotationSystemExactTransport.twoSided]),
    (``L0SewnShoreIso.vertices,[]),
    (``L0SewnShoreIso.darts,[``L0SewnShoreIso.allDarts]),
    (``L0SewnShoreIso.iso,[``PortTangleKempeIsomorphism.ofRetainedDarts]),
    (``L0SewnShoreIso.port_dart,[]),
    (``L0SewnShoreIso.shore_read,[``OpenTangleIsomorphism.sumCoordinate]),
    (``L0SewnShoreIso.initial_field,[``L0SewnShoreIso.shore_read,``L0MinimumGraphPath.graphField_read]),
    (``L0SewnShoreIso.returned_word,[]),
    (``L0SewnShoreIso.pullback_repair,[``L0SewnShoreIso.initial_field,``PortTangleKempeIsomorphism.Iso.history]),
    (``L0SewnShoreIso.pullback_ready,[``L0SewnShoreIso.initial_field,``PortTangleKempeIsomorphism.Iso.history]),
    (``L0MinimumRepairShore.original_vertices,[``L0MinimumGraphPath.original_path_in_repair_trace]),
    (``L0MinimumRepairShore.original_deleted,[``L0MinimumRepairShore.original_vertices]),
    (``L0MinimumRepairShore.keep_left,[``L0MinimumRepairShore.original_deleted]),
    (``L0MinimumRepairShore.keep_right,[``L0MinimumRepairShore.original_deleted]),
    (``L0MinimumRepairShore.exteriorIso,[``L0SewnShoreIso.iso,``L0MinimumRepairShore.keep_left,``L0MinimumRepairShore.keep_right]),
    (``L0MinimumRepairShore.port_original,[``L0MinimumGraphPath.original_path_in_repair_trace]),
    (``L0MinimumRepairShore.order_eq,[``L0MinimumRepairShore.port_original]),
    (``L0MinimumRepairShore.reaches_ready,[``L0MinimumRepairShore.order_eq,``L0SewnShoreIso.pullback_ready]),
    (``L0TwoFaceMinimumRepair.faces_map,[]),
    (``L0TwoFaceMinimumRepair.faces_reverse,[]),
    (``L0TwoFaceMinimumRepair.pair_lengths,[]),
    (``L0TwoFaceMinimumRepair.reversed_lengths,[``L0TwoFaceMinimumRepair.pair_lengths]),
    (``L0TwoFaceMinimumRepair.canonical_false_partner,[``L0MinimumMarkedRegion.marked_partner]),
    (``L0TwoFaceMinimumRepair.source_size,[``GoertzelV24FaceOrbitIncidence.sum_card_orbitFaceDarts_eq_card_darts]),
    (``L0TwoFaceMinimumRepair.canonical_pair_repairs,[``L0MarkedPentagonNative.marked_pair_reaches_ready,``L0MarkedPairNativeRepair.marked_pair_rim_repair,``L0FarPairNativeRepair.marked_pair_rim_repair,``RotationGraphKempeTransport.component_boundary,``L0MinimumRepairShore.reaches_ready,``L0TwoFaceMinimumRepair.source_size]),
    (``L0TwoFaceMinimumRepair.canonical_pair_literal_rim,[``L0TwoFaceMinimumRepair.canonical_pair_repairs,``L0RimCoclosure.class_ready_iff_rim]),
    (``L0TwoFaceMinimumRepair.trapped_class_supplies_larger_minimum,[``L0MinimumPairPositions.trapped_class_supplies_position_or_larger_minimum,``L0TwoFaceMinimumRepair.canonical_false_partner,``L0TwoFaceMinimumRepair.canonical_pair_repairs])]
  let allowed : List Name := [``propext,``Classical.choice,``Quot.sound]
  let forbidden : List Name := [
    `sorryAx,
    `Lean.ofReduceBool,
    `FourColor,
    `MettapediaFourColor,
    `Mettapedia.GraphTheory.Basic,
    `Mettapedia.GraphTheory.FourColor.SourceReconstructionClassical,
    `Mettapedia.GraphTheory.FourColor.WheelRepairData,
    `Mettapedia.GraphTheory.FourColor.ExceptionalRepairData,
    `Mettapedia.GraphTheory.FourColor.L0SignedCountObstruction]
  let mut all : NameSet := {}
  for (root,required) in roots do
    let mut seen : NameSet := {}
    let mut todo := [root]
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
    for name in required do
      unless seen.contains name do
        throwError m!"Missing load-bearing dependency in {root}: {name}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
  logInfo m!"Native two-face minimum: {roots.length} roots; \
    {all.toList.length} declarations; standard axioms only. All three \
    actual shared-edge positions consume the existing native repairs. \
    The same complete source field, marked component, complementary shore \
    and all six original ports are retained through the whole history. \
    Euler supplies the size guard. In the explicit cyclic-five source \
    domain, permanent avoidance supplies a whole-class minimum with at \
    least three faces and two distinct pentagons. Literal rim reconstruction \
    uses the existing Ready consumer. No complete Four Colour theorem or \
    large legacy colouring table supplies the result. Larger-region \
    exchange and unrestricted L0 remain open."
