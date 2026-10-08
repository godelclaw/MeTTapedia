import MettapediaFourColor.StripFoldSurgeryExample
import Lean.Util.CollectAxioms

/-! # Dependency audit of the literal path-fold geometry and induction input -/

open Lean Elab Command
namespace FourColor.StripFoldGeometryAudit

run_cmd do
  let env ← getEnv
  let contracts : List (Name × List Name) := [
    (``Hypermap.contract_preserves_label, [``Hypermap.contractProj_node]),
    (``Hypermap.contract_cface, [``sameCycle_skip]),
    (``Hypermap.contract_dual_precubic, [``Hypermap.contract_cface]),
    (``Hypermap.contract_cnode,
      [``adjoin_sameCycle_swap_mul, ``Hypermap.walkupE_edge_eq_swap_mul]),
    (``StripFoldSurgery.collapsed_tree, [``StripFoldAmbient.uncollapsed]),
    (``StripFoldSurgery.endpoint_labels_ne,
      [``StripFoldSurgery.collapsed_tree, ``Hypermap.contractProj_ne_z]),
    (``StripFoldSurgery.node_label, [``Hypermap.contract_preserves_label]),
    (``StripFoldSurgery.loopless,
      [``StripFoldSurgery.node_label, ``StripFoldSurgery.endpoint_labels_ne]),
    (``StripFoldSurgery.strict_darts, [``Hypermap.card_contract]),
    (``StripFoldSurgery.induction_geometry,
      [``Hypermap.contract_planar, ``StripFoldSurgery.loopless, ``Hypermap.contract_dual_precubic]),
    (``StripFoldSurgery.cnode_iff_label, [``Hypermap.contract_cnode, ``StripFoldSurgery.first_cycle]),
    (``StripFoldSurgery.quotientOfDarts,
      [``StripFoldSurgery.cnode_iff_label, ``StripFoldSurgery.lift]),
    (``StripFoldSurgery.graphColoring_of_quotient,
      [``StripFoldSurgery.edge_label_adj, ``StripFoldSurgery.node_label]),
    (``StripFoldSurgery.quotient_dart_roundtrip, [``StripFoldSurgery.quotientValue_dart]),
    (``StripFoldSurgery.label_surjective, [``StripFoldSurgery.lift, ``StripFoldSurgery.fold_eq_iff]),
    (``StripFoldSurgery.quotient_colour_roundtrip,
      [``StripFoldSurgery.label_surjective, ``StripFoldSurgery.quotientOfDarts_dart]),
    (``StripFoldSurgery.colour_of_induction,
      [``StripFoldSurgery.induction_geometry, ``StripFoldSurgery.strict_darts,
       ``StripFoldSurgery.quotientOfDarts]),
    (``StripFoldSurgery.preparation_of_reading,
      [``StripCyclicReading.Reading.core_stars, ``StripFoldSurgery.colour_of_induction,
       ``StripSpinePreparation.initial]),
    (``StripFoldSurgeryExample.base_geometry,
      [``StripFoldSurgery.induction_geometry, ``StripSixPhaseExample.core_stars]),
    (``StripFoldSurgeryExample.base_darts, [``StripFoldSurgery.strict_darts]),
    (``StripFoldSurgeryExample.high_geometry,
      [``StripFoldSurgery.induction_geometry, ``StripHighPortExample.source_covers]),
    (``StripFoldSurgeryExample.high_darts, [``StripFoldSurgery.strict_darts]),
    (``StripFoldSurgeryExample.high_shared,
      [``StripFoldSurgery.quotientOfDarts, ``StripFoldAmbient.shared_colour]),
    (``StripFoldSurgeryExample.high_colour_roundtrip, [``StripFoldSurgery.quotient_colour_roundtrip])]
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
  logInfo m!"Path-fold geometry and induction: {contracts.length} roots; {all.toList.length} declarations."

end FourColor.StripFoldGeometryAudit
