import Mettapedia.GraphTheory.FourColor.L0WiredCapPhysical
import Mettapedia.GraphTheory.FourColor.L0ForcedCapFace
import Mettapedia.GraphTheory.FourColor.SevenPortPhysicalNoncrossing
import Mettapedia.GraphTheory.FourColor.L0WiredCapSphericalOutside
import Lean.Util.CollectAxioms

/-! Dependency audit of facial wiring, joint component gluing and the
finite alternating-cap repair. Native occurrence supply remains separate. -/

open Lean Elab Command
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let roots : List (Name × List Name) := [
    (``L0ForcedCapFace.equal_continuations_exclude_length,
      [``L0ForcedCapFace.consecutive_colours_ne]),
    (``L0ForcedCapFace.four_corner_wiring,
      [``L0ForcedCapFace.four_edge_arc_closes]),
    (``L0ForcedCapFace.three_edge_arc_forces_hexagon, []),
    (``CubicStarKempeParity.even_subset_empty_or_eq, []),
    (``CubicStarKempeParity.colour_star_closed,
      [``CubicStarKempeParity.even_subset_empty_or_eq]),
    (``PortTangleKempeGluing.region_join, []),
    (``L0WiredCapTangle.cap_cubic, []),
    (``L0WiredCapTangle.proper_field, []),
    (``L0WiredCapTangle.field_region, []),
    (``L0WiredCapFinite.six_mates_complete, []),
    (``L0WiredCapFinite.mates_complete_at,
      [``L0WiredCapFinite.six_mates_complete]),
    (``L0WiredCapPolicy.matching_supplies_move, []),
    (``L0WiredCapPolicy.moves_valid, []),
    (``L0WiredCapPolicy.exchange,
      [``L0WiredCapFinite.mates_complete_at,
       ``L0WiredCapPolicy.matching_supplies_move,
       ``L0WiredCapPolicy.moves_valid]),
    (``L0WiredCapPalette.active_transport, []),
    (``L0WiredCapPalette.swap_transport, []),
    (``L0WiredCapPalette.terminal_finishes_gauged, []),
    (``L0WiredCapPhysical.actualMate_active, []),
    (``L0WiredCapPhysical.lift_selection,
      [``PortTangleKempeGluing.region_join,
       ``CubicStarKempeParity.colour_star_closed]),
    (``L0WiredCapSource.field_forced, []),
    (``L0WiredCapSource.starting_profile,
      [``L0WiredCapSource.field_forced,
       ``L0WiredCapSource.initialProfile_correct]),
    (``L0WiredCapPhysical.reaches_ready,
      [``L0WiredCapPolicy.exchange,
       ``L0WiredCapPhysical.lift_selection,
       ``L0WiredCapPalette.terminal_finishes_gauged]),
    (``L0WiredCapPhysical.alternating_cap_repair,
      [``L0WiredCapSource.starting_profile,
       ``L0WiredCapPhysical.reaches_ready,
       ``L0RimCoclosure.prefix_ready_repair]),
    (``L0WiredCapPhysical.trapped_excludes_alternating_cap,
      [``L0WiredCapPhysical.alternating_cap_reaches_ready]),
    (``SevenPortPhysicalNoncrossing.orderedPhysicalMate_isNoncrossing, []),
    (``PortTangleKempeRestriction.mate_unindex,
      [``L0JunctionPlacement.connected_unindex]),
    (``L0WiredCapSphericalOutside.outside_noncrossing,
      [``SevenPortPhysicalNoncrossing.orderedPhysicalMate_isNoncrossing,
       ``PortTangleKempeRestriction.mate_unindex]),
    (``L0WiredCapSphericalOutside.reaches_ready,
      [``L0WiredCapSphericalOutside.outside_noncrossing,
       ``L0WiredCapPhysical.alternating_cap_reaches_ready])]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let forbidden : List Name := [
    `sorryAx, `Lean.ofReduceBool, `FourColor, `MettapediaFourColor,
    `Mettapedia.GraphTheory.Basic,
    `Mettapedia.GraphTheory.FourColor.SourceReconstructionClassical,
    `Mettapedia.GraphTheory.FourColor.WheelRepairData,
    `Mettapedia.GraphTheory.FourColor.ExceptionalRepairData,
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
        throwError m!"Missing load-bearing dependency in {root}: {name}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
  logInfo m!"Alternating wired cap: {roots.length} roots; \
    {all.toList.length} declarations; literal face closure, cubic-star parity, \
    complete joint updates and physical component histories checked. \
    Native occurrence and general L0 selection are not supplied."
