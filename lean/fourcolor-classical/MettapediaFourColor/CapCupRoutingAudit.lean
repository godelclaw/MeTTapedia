import MettapediaFourColor.AdjacentCapSelection
import Lean.Util.CollectAxioms

open Lean Elab Command FourColor
open Mettapedia.GraphTheory.FourColor.Compositional.CyclicBoundaryMatching

run_cmd do
  let env ← getEnv
  let contracts : List (Name × List Name) := [
    (``KempeCupSplice.involutive, [``KempeCupSplice.close]),
    (``KempeCupSplice.coherent_iff, [``KempeCupSplice.coherent_close]),
    (``KempeCupSplice.connected_iff,
      [``KempeCupSplice.coherent_iff, ``KempeCupSplice.observation_constant]),
    (``KempeCupSplice.noncrossing,
      [``KempeCupSplice.edge_cases, ``KempeCupSplice.partners_noncross]),
    (``KempeCupSplice.delete_cap,
      [``KempeShortBlock.delete_pair, ``KempeCupSplice.noncrossing]),
    (``KempeCupSplice.endpoint_parity,
      [``exists_adjacent_within, ``KempeShortBlock.delete_pair]),
    (``KempeCupSplice.right_corner_readback, [``KempeCupSplice.edge_cases]),
    (``KempeCupSplice.corner_history_readback,
      [``KempeCupSplice.right_corner_readback, ``KempeCupSplice.close_parity]),
    (``KempeCupSplice.corner_seed_history,
      [``KempeCupSplice.corner_history_readback, ``KempeCupSplice.closeMany_involutive]),
    (``AdjacentCapSourceRepair.sideColouring,
      [``StripSourceExtension.colouring, ``AdjacentCapSourceRepair.side_valid]),
    (``AdjacentCapSourceRepair.cornerColouring,
      [``StripSourceExtension.colouring, ``AdjacentCapSourceRepair.corner_valid]),
    (``AdjacentCapSourceRepair.side_readback,
      [``KempeCupSplice.coherent_iff, ``AdjacentCapSourceRepair.sideColouring]),
    (``AdjacentCapSourceRepair.corner_matched_repair,
      [``KempeCupSplice.corner_seed_history, ``KempeCupSplice.endpoint_parity,
        ``KempeChromogramMatching.recover_stable, ``StripSourceExtension.colouring]),
    (``AdjacentCapSourceRepair.middle_corner_repair,
      [``AdjacentCapSourceRepair.corner_matched_repair, ``AdjacentCapSourceRepair.middlePorts]),
    (``AdjacentCapSourceRepair.outer_corner_repair,
      [``AdjacentCapSourceRepair.corner_matched_repair, ``AdjacentCapSourceRepair.outerPorts]),
    (``KempeCupLift.coherent_lift,
      [``KempeCupSplice.coherent_iff, ``KempeCupLift.closed_lift]),
    (``KempeCupLift.coherent_liftMany, [``KempeCupLift.coherent_lift]),
    (``KempeCupLift.liftMany_outside, [``KempeCupLift.lift_outside]),
    (``KempeComponentSwitch.set_switch, [``KempeComponentSwitch.flipSet]),
    (``KempeComponentSwitch.mask_switch, [``KempeComponentSwitch.set_switch]),
    (``AdjacentCapSelection.middle_exit,
      [``KempeCupSplice.endpoint_parity, ``KempeCupLift.pair_excludes]),
    (``AdjacentCapSelection.outer_exit,
      [``KempeCupSplice.endpoint_parity, ``KempeCupLift.close_retains]),
    (``AdjacentCapSelection.middle_side_choice,
      [``KempeCupLift.coherent_liftMany, ``KempeCupLift.pairChoice_coherent]),
    (``AdjacentCapSelection.outer_side_choice,
      [``KempeCupLift.coherent_liftMany, ``KempeCupLift.pairChoice_coherent]),
    (``AdjacentCapSelection.crossing_embed, []),
    (``AdjacentCapSelection.middle_matching,
      [``KempeMajorityRepair.active_mate, ``AdjacentCapSelection.crossing_embed,
        ``AdjacentCapSourceRepair.exteriorPartner_spec]),
    (``AdjacentCapSelection.outer_matching,
      [``KempeMajorityRepair.active_mate, ``AdjacentCapSelection.crossing_embed,
        ``AdjacentCapSourceRepair.exteriorPartner_spec]),
    (``AdjacentCapSelection.coherent_transport, []),
    (``AdjacentCapSelection.side_matched_repair,
      [``AdjacentCapSelection.coherent_transport, ``KempeComponentSwitch.mask_switch,
        ``StripSourceExtension.colouring]),
    (``AdjacentCapSelection.base_repair,
      [``AdjacentCapSelection.middle_repair, ``AdjacentCapSelection.outer_repair,
        ``AdjacentCapSelection.side_matched_repair,
        ``AdjacentCapSourceRepair.corner_matched_repair]),
    (``AdjacentCapSelection.base_graph_repair,
      [``AdjacentCapSelection.base_repair, ``KempeBoundarySplit.GraphTrace]),
    (``AdjacentCapSelection.base_coclosure,
      [``AdjacentCapSelection.base_graph_repair, ``KempeClosed, ``KempeCoclosure])]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.Bulk,
    `FourColor.fourColorTheorem, `FourColor.CompositionalComplete,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `FourColor.ResidualSeedRepairData, `FourColor.DiamondProfileData]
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
        if forbidden.any (·.isPrefixOf name) then
          throwError m!"Forbidden dependency in {root}: {name}"
        if let some info := env.find? name then
          todo := info.getUsedConstantsAsSet.toList ++ todo
    for name in required do
      unless seen.contains name do
        throwError m!"Missing semantic dependency in {root}: {name}"
    for name in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains name do
        throwError m!"Unexpected axiom in {root}: {name}"
    logInfo m!"Audited {root}"
  logInfo m!"Adjacent-cap routing: {contracts.length} roots; {all.toList.length} declarations."
