import MettapediaFourColor.StripNeighbourExample
import Lean.Util.CollectAxioms

/-! # Trust and semantic dependency audit of neighbour-controlled reconstruction -/

open Lean Elab Command
namespace FourColor.StripNeighbourAudit

run_cmd do
  let env ← getEnv
  let contracts : List (Name × List Name) := [
    (``StripNeighbourRepair.core_valid,
      [``StripNeighbourRepair.core_lists, ``StripNeighbourRepair.core_edges]),
    (``StripNeighbourRepair.nine_outside,
      [``SimpleGraph.Coloring.mem_kempeComponentSet_of_adj]),
    (``StripNeighbourRepair.guards_of_five_neighbours, []),
    (``StripNeighbourRepair.released, [``SimpleGraph.KempeNeighborRelease.second]),
    (``StripNeighbourRepair.history, [``SimpleGraph.KempeNeighborRelease.history]),
    (``StripNeighbourRepair.after_lists,
      [``StripNeighbourRepair.list_step, ``StripNeighbourRepair.nine_outside]),
    (``StripNeighbourRepair.repair,
      [``StripNeighbourRepair.core_valid, ``StripSourceExtension.colouring,
       ``StripNeighbourRepair.history]),
    (``StripNeighbourReconstruction.whole_repair,
      [``StripNeighbourRepair.repair, ``StripNeighbourRepair.guards_of_five_neighbours,
       ``PatchBoundaryGluing.reconstruct, ``StripSpinePreparation.lift]),
    (``StripFoldRepairInvariant.no_middle_quotient,
      [``StripFoldAmbient.uncollapsed, ``StripFoldRepairInvariant.forced_one,
       ``StripFoldRepairInvariant.forced_two]),
    (``StripNeighbourExample.planar, [``GraphTriangulationEuler.planar_iff_balance]),
    (``StripNeighbourExample.minimum_degree, [``GraphRotationRows.Rows.degree]),
    (``StripNeighbourExample.core_stars, []),
    (``StripNeighbourExample.source_faces, []),
    (``StripNeighbourExample.first,
      [``StripNeighbourExample.first_checked]),
    (``StripNeighbourExample.first_members,
      [``SimpleGraph.KempeSeparatedChains.Certificate.component_mem]),
    (``StripNeighbourExample.release_guards,
      [``StripNeighbourRepair.guards_of_five_neighbours,
       ``StripNeighbourExample.first_guards, ``StripNeighbourExample.five_neighbours]),
    (``StripNeighbourExample.repair, [``StripNeighbourRepair.history]),
    (``StripNeighbourExample.reconstructed, [``StripNeighbourReconstruction.whole_repair]),
    (``StripNeighbourExample.intermediate_not_fold,
      [``StripFoldRepairInvariant.no_middle_quotient, ``StripNeighbourExample.first_values]),
    (``StripNeighbourExample.inductionInput, [``StripNeighbourExample.quotient_proper]),
    (``StripNeighbourExample.supplied_input, [``StripFoldSurgery.exteriorColour]),
    (``StripNeighbourExample.smaller_geometry, [``StripFoldSurgery.induction_geometry]),
    (``StripNeighbourExample.strict_darts, [``StripFoldSurgery.strict_darts])]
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
  logInfo m!"Neighbour-controlled reconstruction: {contracts.length} roots; {all.toList.length} declarations."

end FourColor.StripNeighbourAudit
