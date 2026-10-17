import Mettapedia.GraphTheory.FourColor.L0BlueClosingLens
import Mettapedia.GraphTheory.FourColor.L0SingleContactGrowthExample
import Mettapedia.GraphTheory.FourColor.L0BlueClosingNative
import Mettapedia.GraphTheory.FourColor.L0BlueClosingComponent
import Mettapedia.GraphTheory.FourColor.L0BlueSourceGrowth
import Mettapedia.GraphTheory.FourColor.L0BlueClosingPreparation
import Lean.Util.CollectAxioms

/-! Audit the shared outside lens, native blue-core geometry and the
single-contact growth law. Original six-port locks supply a boundary-free
single-contact component in the blue two-pentagon branch and a strict
whole-source growth step fixing every edge touching the original path.
A closing component missing the old path middle also supplies the red
profile and a literal rim repair. Repeated supply and multiple contacts
remain open. -/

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
       ``L0BlueClosingBoundary.initial_word]),
    (``L0BlueClosingExchange.first_component,
      [``PartialCubicShoreRegion.chain_component]),
    (``L0BlueClosingExchange.current_outside_fixed,[]),
    (``L0BlueClosingRetraction.native_reach,
      [``L0BlueClosingRetraction.core_edge,
       ``L0BlueClosingRetraction.native_edge]),
    (``L0BlueClosingRetraction.dart_to_outside,
      [``L0BlueClosingExchange.current_outside_fixed]),
    (``L0BlueClosingLockTransport.permanent_connections,
      [``L0CanonicalObstruction.physical_mate_forced,
       ``L0CanonicalExchangeLocks.exchange_mate_forced,
       ``L0BlueClosingExchange.indexed_history]),
    (``L0BlueClosingLockTransport.permanent_joined_locks,
      [``L0BlueClosingLockTransport.connection_transports,
       ``L0BlueClosingRetraction.native_reach,
       ``L0BlueClosingLockTransport.port_anchor]),
    (``L0BlueClosingLockTransport.permanent_supplies_lens,
      [``L0BlueClosingLockTransport.permanent_joined_locks,
       ``L0BlueClosingBoundary.locks_supply_lens]),
    (``L0BlueClosingComponent.no_port,
      [``L0BlueClosingLockTransport.port_anchor,
       ``L0BlueClosingRetraction.native_reach]),
    (``L0BlueClosingComponent.single_contact,
      [``L0BlueClosingRetraction.native_reach,
       ``PartialCubicShoreRegion.reversal_step]),
    (``L0BlueClosingComponent.permanent_exchange,
      [``L0BlueClosingLockTransport.permanent_supplies_lens,
       ``L0BlueClosingComponent.single_contact,
       ``L0BlueClosingComponent.no_port,
       ``L0BlueClosingComponent.exchange_history,
       ``L0BlueClosingComponent.boundary_fixed]),
    (``RotationShoreKempeLift.closed_component,
      [``RotationShoreKempeLift.connected_maps_to_source,
       ``RotationShoreKempeLift.same_edge_connected]),
    (``RotationShoreKempeLift.switch_commutes,
      [``RotationShoreKempeLift.closed_component]),
    (``L0BlueSourceComponents.marked_component,
      [``RotationShoreKempeLift.closed_component,
       ``PartialCubicShoreRegion.chain_component]),
    (``L0BlueSourceComponents.cross_lift,
      [``RotationShoreKempeLift.switch_commutes]),
    (``L0BlueSourceComponents.only_contact,
      [``L0BlueSourceComponents.cross_lift,
       ``L0BlueSourceComponents.marked_component]),
    (``L0BlueSourceGrowth.surviving_connected,
      [``L0BlueSourceComponents.marked_component,
       ``L0BlueSourceComponents.edge_eq_iff]),
    (``L0BlueSourceGrowth.strict_growth,
      [``SimpleGraph.Coloring.single_contact_component_grows,
       ``L0BlueSourceComponents.only_contact,
       ``L0BlueSourceGrowth.surviving_connected]),
    (``L0BlueSourceGrowth.permanent_growth,
      [``L0BlueClosingComponent.permanent_exchange,
       ``L0BlueSourceGrowth.strict_growth,
       ``L0BlueSourceGrowth.swapped_tait,
       ``L0BlueSourceComponents.cross_lift]),
    (``L0BlueClosingPreparation.cap_not_chosen,
      [``L0BlueSourceComponents.marked_component,
       ``L0BlueSourceComponents.edge_eq_iff]),
    (``L0BlueClosingPreparation.no_port,
      [``L0BlueClosingPreparation.native_to_source,
       ``L0BlueClosingPreparation.cap_not_chosen]),
    (``L0BlueClosingPreparation.transport,
      [``RotationShoreKempeLift.switch_commutes,
       ``L0BlueClosingPreparation.no_port]),
    (``L0BlueClosingPreparation.prepared_profile,
      [``L0BlueClosingPreparation.transport,
       ``L0BlueClosingPreparation.cap_not_chosen]),
    (``L0BlueClosingPreparation.repairs_of_separate,
      [``L0BlueClosingPreparation.prepared_profile,
       ``L0RedClosingExchange.repairs]),
    (``L0BlueClosingPreparation.repairs_or_middle,
      [``L0BlueClosingPreparation.repairs_of_separate]),
    (``L0BlueClosingPreparation.trapped_forces_middle,
      [``L0BlueClosingPreparation.repairs_of_separate]),
    (``L0BlueClosingPreparation.indexed_trapped_forces_middle,
      [``L0BlueClosingPreparation.trapped_forces_middle,
       ``PortTangleKempeIsomorphism.Iso.history])]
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
    Permanent original six-port blocking supplies the shared lens and a whole boundary-free \
    red/purple component meeting the marked component in exactly one original edge. \
    This result is uniform in outside path length and permits returns at the retained tip. \
    The supplied exchange lifts to exactly one whole source component, and its actual switch \
    strictly grows the marked component while fixing every edge touching the original path. \
    A closing red/blue component missing the old middle edge transports the entire blue profile \
    to the red profile and composes with its literal rim reconstruction. Permanent blocking \
    therefore forces the closing and middle source edges into the same actual component. \
    Repeated supply, multiple contacts and classwise selection remain open."
