import Mettapedia.GraphTheory.FourColor.ThreePortKempeClassTransport
import Lean.Util.CollectAxioms

/-! Audit three-port class transport, complete physical histories and the
literal six-port L0 reconstruction consumer. Global selection is not asserted. -/

open Lean Elab Command Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let roots : List (Name × List Name) := [
    (``ThreePortKempeClassTransport.joined_region, []),
    (``ThreePortKempeClassTransport.three_port_distinct,
      [``GoertzelV24PortTangleCutParity.sum_boundaryWord_eq_zero]),
    (``ThreePortKempeClassTransport.three_port_connected,
      [``ThreePortKempeClassTransport.three_port_distinct,
       ``GoertzelV24PortTanglePhysicalKempeClosure.physicalMate_eq_iff_of_active]),
    (``ThreePortKempeClassTransport.collapse_proper,
      [``ThreePortKempeClassTransport.three_port_distinct]),
    (``ThreePortKempeClassTransport.lifted_region,
      [``ThreePortKempeClassTransport.core_port_selection,
       ``ThreePortKempeClassTransport.joined_region]),
    (``ThreePortKempeClassTransport.lifted_switch_retains_exterior, []),
    (``ThreePortKempeClassTransport.lift_history,
      [``ThreePortKempeClassTransport.lifted_region,
       ``ThreePortKempeClassTransport.lifted_switch_retains_exterior]),
    (``ThreePortKempeClassTransport.projected_region,
      [``ThreePortKempeClassTransport.three_port_selection,
       ``PortTangleKempeRestriction.region_restrict₂]),
    (``ThreePortKempeClassTransport.project_switch,
      [``ThreePortKempeClassTransport.core_ext]),
    (``ThreePortKempeClassTransport.project_history,
      [``ThreePortKempeClassTransport.project_switch]),
    (``ThreePortKempeClassTransport.reachable_exterior_iff,
      [``ThreePortKempeClassTransport.lift_history,
       ``ThreePortKempeClassTransport.project_history]),
    (``ThreePortKempeClassTransport.reachable_boundary_iff,
      [``ThreePortKempeClassTransport.lift_history,
       ``ThreePortKempeClassTransport.project_history]),
    (``ThreePortKempeClassTransport.closing_reconstruction,
      [``GoertzelV24PortTangleGluing.isProper_of_restricts]),
    (``ThreePortKempeClassTransport.replacement_reconstruction_iff,
      [``ThreePortKempeClassTransport.lift_history,
       ``ThreePortKempeClassTransport.project_history,
       ``ThreePortKempeClassTransport.closing_reconstruction]),
    (``ThreePortKempeClassTransport.l0_reconstruction_iff,
      [``ThreePortKempeClassTransport.replacement_reconstruction_iff]),
    (``PortTangleKempeRestriction.selected_iff_component_union, [])]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let forbidden : List Name := [
    `sorryAx, `Lean.ofReduceBool, `FourColor, `MettapediaFourColor,
    `Mettapedia.GraphTheory.Basic,
    `Mettapedia.GraphTheory.FourColor.SourceReconstructionClassical,
    `Mettapedia.GraphTheory.FourColor.L0SignedCountObstruction]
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
        throwError m!"Missing transport dependency in {root}: {name}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
  logInfo m!"Three-port class transport: {roots.length} roots; \
    {all.toList.length} declarations; complete exterior reachability, \
    closed-cycle coordination, physical history lifting and projection, \
    and literal L0 reconstruction equivalence. Core selection is open."
