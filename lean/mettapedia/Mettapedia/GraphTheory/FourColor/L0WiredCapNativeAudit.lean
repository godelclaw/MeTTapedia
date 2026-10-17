import Mettapedia.GraphTheory.FourColor.L0WiredCapNativeRecognition
import Lean.Util.CollectAxioms

/-! Audit the exact native occurrence, derived matching guards and
transported actual repair. Universal pattern supply remains open. -/
open Lean Elab Command
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let roots : List (Name × List Name) := [
    (``CyclicFiveSevenPortConnectivity.component_cost,
      [``CyclicFiveBoundary.hasCycle_of_boundary_card_lt_card_add_two]),
    (``CyclicFiveSevenPortConnectivity.complement_connected,
      [``CyclicFiveSevenPortConnectivity.component_cost]),
    (``L0WiredCapPatch.boundary_return, []),
    (``L0WiredCapPatch.occurrence,
      [``OpenTangleIsomorphism.ofRetainedDarts]),
    (``L0WiredCapPatch.actual_connected, [``L0WiredCapPatch.occurrence]),
    (``L0WiredCapBoundary.outside_connected,
      [``CyclicFiveSevenPortConnectivity.complement_connected]),
    (``L0WiredCapBoundary.outside_return,
      [``L0WiredCapPatch.boundary_return]),
    (``L0WiredCapBoundary.outside_noncrossing,
      [``L0WiredCapBoundary.noncrossing_reflect,
       ``SevenPortPhysicalNoncrossing.orderedPhysicalMate_isNoncrossing]),
    (``PortTangleKempeIsomorphism.Iso.history,
      [``PortTangleKempeIsomorphism.Iso.map_switch,
       ``PortTangleKempeIsomorphism.Iso.region]),
    (``L0WiredCapDecomposition.nativeDarts, []),
    (``L0WiredCapDecomposition.isomorphism,
      [``L0WiredCapDecomposition.nativeDarts,
       ``L0WiredCapDecomposition.ambient_alpha,
       ``L0WiredCapDecomposition.ambient_vertex]),
    (``L0WiredCapPath.occurrence,
      [``L0WiredCapPath.native_port_opposite]),
    (``L0WiredCapPath.ordered_ports,
      [``L0WiredCapPath.native_port_opposite]),
    (``L0WiredCapNative.reaches_ready,
      [``L0WiredCapPhysical.alternating_cap_reaches_ready,
       ``L0WiredCapBoundary.outside_noncrossing,
       ``L0WiredCapBoundary.outside_connected,
       ``L0WiredCapDecomposition.isomorphism,
       ``L0WiredCapPath.ordered_ports,
       ``PortTangleKempeIsomorphism.Iso.history]),
    (``L0WiredCapNative.rim_repair,
      [``L0WiredCapNative.reaches_ready,
       ``L0ShoreCompletion.native_guards,
       ``L0RimCoclosure.prefix_ready_repair]),
    (``L0WiredCapChordSplit.different_orbits,
      [``L0WiredCapChordSplit.checked]),
    (``L0WiredCapCyclicFiveExposure.seven_ports_leave,
      [``L0WiredCapChordSplit.different_orbits,
       ``L0WiredCapCyclicFiveExposure.phi_with_chord,
       ``L0WiredCapBoundary.outside_connected,
       ``GoertzelV24CanonicalHubCyclicity.canonicalHubRotation_isCycle_of_planarBond]),
    (``L0WiredCapCyclicFiveExposure.face_geometry,
      [``L0WiredCapCyclicFiveExposure.seven_ports_leave,
       ``L0WiredCapTrace.face_readings_supply_injective_trace]),
    (``L0WiredCapNativeRecognition.face_readings_supply_native_selection,
      [``L0WiredCapCyclicFiveExposure.face_geometry,
       ``L0WiredCapNative.reaches_ready])]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let forbidden : List Name := [
    `sorryAx, `Lean.ofReduceBool, `FourColor, `MettapediaFourColor,
    `Mettapedia.GraphTheory.Basic,
    `Mettapedia.GraphTheory.FourColor.SourceReconstructionClassical,
    `Mettapedia.GraphTheory.FourColor.WheelRepairData,
    `Mettapedia.GraphTheory.FourColor.ExceptionalRepairData]
  let mut all : NameSet := {}
  for (root, required) in roots do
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
    if root == ``L0WiredCapCyclicFiveExposure.face_geometry ||
        root == ``L0WiredCapNativeRecognition.face_readings_supply_native_selection then
      for excluded in [``L0WiredCapTrace.face_geometry_internal_six,
          ``L0WiredCapTrace.seven_ports_leave,
          ``PartialCubicDartSeparation.Realization.unpaired_leaves_of_internalSix] do
        if seen.contains excluded then
          throwError m!"Stronger internal-six recognition dependency in {root}: {excluded}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
  logInfo m!"Native alternating-cap repair: {roots.length} roots; {all.toList.length} declarations; \
    exact native path, original ordered ports, spherical matching guards and actual \
    complete-field repair checked; cyclic-five geometry supplies every port. \
    Universal pattern and initial-colouring supply remain open."
