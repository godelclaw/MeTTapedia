import Mettapedia.GraphTheory.FourColor.L0BlueClosingLens
import Mettapedia.GraphTheory.FourColor.L0SingleContactGrowthExample
import Mettapedia.GraphTheory.FourColor.L0BlueClosingNative
import Lean.Util.CollectAxioms

/-! Audit the shared outside lens, native blue-core geometry and the
single-contact growth law. Original six-port lock transport, repeated
exchange supply and the treatment of multiple contacts remain open. -/

open Lean Elab Command
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let roots : List (Name × List Name) := [
    (``SimpleGraph.Walk.IsCycle.connected_induce_without_base,[]),
    (``Compositional.AlternatingLens.joint_locks_force_matching,[]),
    (``Compositional.AlternatingLens.closed_lens,
      [``Compositional.AlternatingLens.joint_locks_force_matching]),
    (``Compositional.AlternatingLens.attached_reach_iff,
      [``Compositional.AlternatingLens.network_reach_lifts]),
    (``Compositional.AlternatingLens.actual_locks_force_closed_lens,
      [``Compositional.AlternatingLens.attached_reach_iff,
       ``Compositional.AlternatingLens.closed_lens]),
    (``L0BlueClosingLens.outside_reach,
      [``PortTangleCircuitMultigraph.port_reach_iff]),
    (``L0BlueClosingLens.locked_readings_supply_lens,
      [``Compositional.AlternatingLens.actual_locks_force_closed_lens,
       ``L0BlueClosingLens.outside_reach]),
    (``SimpleGraph.Coloring.single_contact_component_grows,
      [``SimpleGraph.Coloring.swapOnKempeComponent]),
    (``SimpleGraph.Coloring.surviving_support_preconnected_of_isCycles,
      [``SimpleGraph.Walk.IsCycle.connected_induce_without_base]),
    (``SimpleGraph.Coloring.single_contact_cycle_grows,
      [``SimpleGraph.Coloring.single_contact_component_grows,
       ``SimpleGraph.Coloring.surviving_support_preconnected_of_isCycles]),
    (``L0SingleContactGrowthExample.strict_growth,
      [``SimpleGraph.Coloring.single_contact_cycle_grows,
       ``L0SingleContactGrowthExample.two_factor]),
    (``L0SingleContactGrowthExample.old_path_fixed,
      [``L0SingleContactGrowthExample.cross_component]),
    (``L0SingleContactGrowthExample.exact_growth,
      [``L0SingleContactGrowthExample.old_component,
       ``L0SingleContactGrowthExample.grown_component]),
    (``L0BlueClosingGeometry.vertex_injective,
      [``PartialCubicDartSeparation.Realization.separatesWith_sound]),
    (``L0BlueClosingGeometry.supplied_colours,
      [``L0RedClosingColours.star_of_two,
       ``L0RedClosingColours.reading_injective]),
    (``CyclicFiveEightPortConnectivity.complement_connected,
      [``CyclicFiveSevenPortConnectivity.component_cost]),
    (``L0BlueClosingCore.ports_exposed,
      [``L0BlueClosingGeometry.vertex_injective,
       ``L0RedClosingSeparation.cap_exposed,
       ``PartialCubicDartSeparation.Realization.unpaired_no_short_path]),
    (``L0BlueClosingCore.blue_saturated,[]),
    (``L0BlueClosingCore.outside_connected,
      [``CyclicFiveEightPortConnectivity.complement_connected,
       ``L0BlueClosingCore.blue_saturated]),
    (``L0BlueClosingCore.marked_pair_core,
      [``L0RedClosingColours.marked_perimeter,
       ``L0RedClosingColours.supplied_closing,
       ``L0BlueClosingGeometry.supplied_colours,
       ``L0BlueClosingCore.ports_exposed,
       ``L0BlueClosingCore.outside_connected]),
    (``L0BlueClosingPatch.occurrence,
      [``OpenTangleIsomorphism.ofRetainedDarts]),
    (``L0BlueClosingPatch.boundary_return,[]),
    (``L0BlueClosingBoundary.outside_return,
      [``GoertzelV24ComplementaryShoreBoundaryOrder.boundarySuccessors_opposite_of_planarBond]),
    (``L0BlueClosingBoundary.outside_noncrossing,
      [``Compositional.CyclicBoundaryMatching.physicalMateInCoordinates_isNoncrossing,
       ``L0BlueClosingBoundary.boundaryData,
       ``L0BlueClosingBoundary.noncrossing_reflect]),
    (``L0BlueClosingBoundary.initial_word,[]),
    (``L0BlueClosingBoundary.locks_supply_lens,
      [``Compositional.AlternatingLens.actual_locks_force_closed_lens,
       ``L0BlueClosingBoundary.outside_noncrossing]),
    (``L0BlueClosingNative.marked_pair_outside,
      [``L0BlueClosingCore.marked_pair_core,
       ``L0BlueClosingBoundary.outside_noncrossing,
       ``L0BlueClosingBoundary.initial_proper,
       ``L0BlueClosingBoundary.initial_word])]
  let allowed : List Name := [``propext,``Classical.choice,``Quot.sound]
  let forbidden : List Name := [
    `sorryAx,`Lean.ofReduceBool,`FourColor,`MettapediaFourColor,
    `Mettapedia.GraphTheory.Basic,
    `Mettapedia.GraphTheory.FourColor.SourceReconstructionClassical,
    `Mettapedia.GraphTheory.FourColor.WheelRepairData,
    `Mettapedia.GraphTheory.FourColor.ExceptionalRepairData,
    `Mettapedia.GraphTheory.FourColor.L0WiredCapPolicy]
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
  logInfo m!"Blue junction and single-contact growth: {roots.length} roots; \
    {all.toList.length} declarations; standard axioms only. \
    Native marked geometry supplies an exposed12vertex core and its ordered8port outside; \
    the same actual source field restricts properly and every proper outside field is noncrossing. \
    Shared outside paths supply the lens for the explicit joint readings; \
    one actual cross-component switch strictly grows a marked two-factor cycle. \
    The retained source example fixes the original path and grows from 8 to 40 edges. \
    No repair table or complete Four Colour theorem. \
    Original six-port lock transport, multiple contacts and classwise selection remain open."
