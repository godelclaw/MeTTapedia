import Mettapedia.GraphTheory.FourColor.L0MarkedPairNativeRepair
import Lean.Util.CollectAxioms

/-! Audit native occurrence supply, joint class selection and literal rim
reconstruction for the marked pentagon-pair source. Every conclusion has
an actual component history. Universal supply of this marked source is
not asserted. -/

open Lean Elab Command
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let roots : List (Name × List Name) := [
    (``Compositional.ConnectedShoreLeafDeletion.connected,[]),
    (``L0BlueSourcePatch.boundary_return,[]),
    (``L0BlueSourcePatch.occurrence,[]),
    (``L0BlueSourceChord.different_orbits,[]),
    (``L0BlueSourceExposure.return_pair,[]),
    (``L0BlueSourceExposure.outside_connected_under_return,
      [``Compositional.ConnectedShoreLeafDeletion.connected]),
    (``L0BlueSourceExposure.return_impossible,
      [``L0BlueSourceChord.different_orbits,
       ``L0BlueSourceExposure.outside_connected_under_return]),
    (``L0BlueSourceExposure.nine_ports_leave,
      [``L0BlueSourceExposure.return_impossible,
       ``L0BlueSourceExposure.return_pair]),
    (``CyclicBoundaryGeneralTrail.no_disjoint_trail_between_boundary_arcs_any_endpoints,[]),
    (``ComplementaryShoreKempeNoncrossing.physical_mate_noncrossing,
      [``CyclicBoundaryGeneralTrail.no_disjoint_trail_between_boundary_arcs_any_endpoints]),
    (``ComplementaryShoreKempeNoncrossing.physical_mate_in_opposite_coordinates,
      [``ComplementaryShoreKempeNoncrossing.physical_mate_noncrossing]),
    (``L0BlueSourceNative.outside_noncrossing,
      [``ComplementaryShoreKempeNoncrossing.physical_mate_noncrossing]),
    (``L0BlueSourceNative.marked_pair_window,
      [``L0BlueClosingCore.marked_pair_core,
       ``L0BlueSourceExposure.nine_ports_leave,
       ``L0BlueSourceNative.outside_noncrossing]),
    (``L0BlueWindowNativeIso.rawVertex_injective,[]),
    (``L0BlueWindowNativeIso.rawVertex_surjective,[]),
    (``L0BlueWindowNativeIso.raw_injective,[]),
    (``L0BlueWindowNativeIso.raw_surjective,[]),
    (``L0BlueWindowNativeIso.raw_alpha,[]),
    (``L0BlueWindowNativeIso.iso,
      [``L0BlueWindowNativeIso.rawVertex_injective,
       ``L0BlueWindowNativeIso.rawVertex_surjective,
       ``L0BlueWindowNativeIso.raw_injective,
       ``L0BlueWindowNativeIso.raw_surjective,
       ``L0BlueWindowNativeIso.raw_alpha]),
    (``L0BlueWindowNativeIso.iso_boundary,[]),
    (``L0BlueWindowNativeIso.iso_ordered_word,
      [``L0BlueWindowNativeIso.iso_boundary]),
    (``L0BlueWindowNativeIso.native_noncrossing,
      [``ComplementaryShoreKempeNoncrossing.physical_mate_in_opposite_coordinates]),
    (``L0BlueWindowNativeSelection.normalised_local,[]),
    (``L0BlueWindowNativeSelection.normalised_word,[]),
    (``L0BlueWindowNativeSelection.reachable_ready,
      [``L0BlueWindowSelection.reachable_ready,
       ``L0BlueSourceNative.outside_noncrossing,
       ``L0BlueWindowNativeIso.iso_ordered_word]),
    (``L0BlueWindowNativeSelection.repairs,
      [``L0BlueWindowNativeSelection.reachable_ready,
       ``L0BlueWindowNativeIso.native_noncrossing,
       ``L0RimCoclosure.physical_ready_repair]),
    (``PortTangleKempeAtomicHistory.finset_switch_atomic,
      [``PortTangleKempeAtomicHistory.remaining_region]),
    (``PortTangleKempeAtomicHistory.History.toAtomic,
      [``PortTangleKempeAtomicHistory.finset_switch_atomic]),
    (``L0BlueNativeRepair.marked_pair_rim_repair,
      [``L0BlueSourceNative.marked_pair_window,
       ``L0BlueWindowNativeSelection.repairs,
       ``PortTangleKempeAtomicHistory.History.toAtomic,
       ``L0RimCoclosure.literal_rim]),
    (``L0MarkedPairNativeRepair.closing_colour_cases,[]),
    (``L0MarkedPairNativeRepair.marked_pair_rim_repair,
      [``L0MarkedPairNativeRepair.closing_colour_cases,
       ``L0RedClosingNative.marked_pair_rim_repair,
       ``L0BlueNativeRepair.marked_pair_rim_repair])]
  let allowed : List Name := [``propext,``Classical.choice,``Quot.sound]
  let forbidden : List Name := [
    `sorryAx,`Lean.ofReduceBool,`FourColor,`MettapediaFourColor,
    `Mettapedia.GraphTheory.Basic,
    `Mettapedia.GraphTheory.FourColor.SourceReconstructionClassical,
    `Mettapedia.GraphTheory.FourColor.WheelRepairData,
    `Mettapedia.GraphTheory.FourColor.ExceptionalRepairData,
    `Mettapedia.GraphTheory.FourColor.L0WiredCapPolicy,
    `Mettapedia.GraphTheory.FourColor.L0SignedCountObstruction,
    `Mettapedia.GraphTheory.FourColor.L0BlueClosingPreparation]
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
  logInfo m!"Native marked-pair repair: {roots.length} roots; {all.toList.length} declarations; \
    standard axioms only. Native geometry supplies all nine exposed contacts and \
    every current noncrossing outside matching. Exact vertex, dart and original \
    six-port isomorphisms transport joint class-count selection. Both closing \
    colours yield a literal rim and a history of single current maximal components. \
    No complete Four Colour theorem, old repair table or favourable future field \
    is consumed. Universal marked-source supply remains open."
