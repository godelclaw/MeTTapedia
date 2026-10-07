import MettapediaFourColor.StripFoldRepairExample
import Lean.Util.CollectAxioms

/-! # Dependency audit for the joint path-fold input and adaptive consumers -/

open Lean Elab Command
namespace FourColor.StripFoldAudit

run_cmd do
  let env ← getEnv
  let contracts : List (Name × List Name) := [
    (``SimpleGraph.Coloring.palette_remains_observed,
      [``SimpleGraph.Coloring.read_on_active_chain]),
    (``StripFoldInput.restore,
      [``StripFoldInput.filled_valid, ``StripSourceExtension.colouring]),
    (``StripFoldAmbient.uncollapsed, [``StripFoldAmbient.end_nonadjacent]),
    (``StripFoldAmbient.shared_colour, [``StripFoldAmbient.readback]),
    (``StripFoldAmbient.descend,
      [``StripFoldAmbient.middle_ne, ``StripFoldAmbient.landing_colour]),
    (``StripFoldAmbient.readback_descend,
      [``StripFoldAmbient.descend, ``StripFoldAmbient.readback]),
    (``StripFoldAmbient.strict_size,
      [``StripFoldAmbient.deleted_card, ``Fintype.card_subtype_compl]),
    (``StripFoldExample.planar, [``GraphTriangulationEuler.planar_iff_balance]),
    (``StripFoldExample.quotientIso,
      [``StripFoldExample.reduced_eq, ``StripFoldExample.quotient_square]),
    (``StripFoldExample.readback,
      [``StripFoldAmbient.readback, ``StripFoldExample.inductionInput]),
    (``StripFoldRepairExample.prepared_readback,
      [``StripFoldAmbient.readback_descend, ``StripFoldExample.inductionInput_roundtrip]),
    (``StripFoldRepairExample.phase_blocked,
      [``SimpleGraph.Coloring.palette_remains_observed]),
    (``StripFoldRepairExample.no_one_pair_restoration,
      [``StripFoldRepairExample.any_pair_blocked]),
    (``StripFoldRepairExample.history,
      [``SimpleGraph.KempeSeparatedChains.Certificate.step, ``StripFoldRepairExample.command_eq]),
    (``StripFoldRepairExample.reconstructed,
      [``StripFoldAmbient.restore, ``StripFoldRepairExample.free_neighbours]),
    (``StripFoldRepairExample.no_colour_only_observer_on_induction_inputs,
      [``StripFoldRepairExample.prepared_readback,
       ``StripFoldRepairExample.no_one_pair_restoration,
       ``StripFoldRepairExample.reconstructed])]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.Bulk,
    `FourColor.fourColorTheorem, `FourColor.CompositionalComplete,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `FourColor.ResidualSeedRepairData, `FourColor.DiamondProfileData,
    `FourColor.StripSixJointRepair]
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
  logInfo m!"Joint fold input: {contracts.length} roots; {all.toList.length} declarations."

end FourColor.StripFoldAudit
