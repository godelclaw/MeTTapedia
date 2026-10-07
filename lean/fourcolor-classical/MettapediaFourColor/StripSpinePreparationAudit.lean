import MettapediaFourColor.StripSpinePreparationExample
import Lean.Util.CollectAxioms

/-! # Dependency audit for structural three-hole preparation -/

open Lean Elab Command
namespace FourColor.StripSpinePreparationAudit

run_cmd do
  let env ← getEnv
  let contracts : List (Name × List Name) := [
    (``SimpleGraph.Coloring.bridge_colours_of_card,
      [``Finset.card_image_le, ``Finset.card_filter_add_card_filter_not]),
    (``SimpleGraph.Coloring.partial_swap_lifts_vertex_palette,
      [``SimpleGraph.Coloring.bridge_colours_of_card,
       ``SimpleGraph.Coloring.mem_kempeClosure_of_pointwise_swap]),
    (``SimpleGraph.Coloring.kempeClosure_lifts_vertex_palette,
      [``SimpleGraph.Coloring.partial_swap_lifts_vertex_palette]),
    (``SimpleGraph.KempeRelativePalette.extension, [``Finset.card_image_le]),
    (``SimpleGraph.KempeRelativePalette.lifts,
      [``SimpleGraph.Coloring.kempeClosure_lifts_vertex_palette]),
    (``StripSpinePreparation.peel,
      [``StripSpinePreparation.later_cover, ``StripSpinePreparation.later_card]),
    (``StripSpinePreparation.initial,
      [``SimpleGraph.KempeRelativePalette.extension, ``StripSpinePreparation.peel]),
    (``StripSpinePreparation.lift,
      [``SimpleGraph.KempeRelativePalette.lifts, ``StripSpinePreparation.peel,
       ``Mettapedia.GraphTheory.FourColor.KempeChainCertificate.nonempty_history_iff]),
    (``StripSpinePreparationExample.initial,
      [``StripSpinePreparation.initial, ``StripSpinePreparationExample.source_covers]),
    (``StripSpinePreparationExample.lift_actual,
      [``StripSpinePreparation.lift, ``StripJointPrefixTransport.project_history,
       ``StripSpinePreparationExample.ghost_actual]),
    (``StripSpinePreparationExample.prepared_cap_repair,
      [``StripSpinePreparationExample.lift_actual, ``StripCapEdgeExample.whole_repair,
       ``PatchBoundaryGluing.reconstruct])]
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
  logInfo m!"Structural preparation: {contracts.length} roots; {all.toList.length} declarations."

end FourColor.StripSpinePreparationAudit
