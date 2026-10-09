import MettapediaFourColor.GrownCapRepair
import Lean.Util.CollectAxioms

/-! The first grown cap has a geometry-derived selector, native witnesses
and histories of actual original components. This audit checks their proof
dependencies. It does not establish a literal smaller planar replacement
or a reconstruction theorem for arbitrary surrounding maps.
-/

open Lean Elab Command
open FourColor

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let roots : List (Name × List Name) := [
    (``Mettapedia.GraphTheory.Kempe.AnnularFoldSelection.Cells.blocked_alternates, []),
    (``Mettapedia.GraphTheory.Kempe.AnnularFoldSelection.Cells.unlock, []),
    (``AnnularFoldGeometry.select,
      [``Mettapedia.GraphTheory.Kempe.AnnularFoldSelection.Cells.unlock]),
    (``Mettapedia.GraphTheory.Kempe.Identification.QuotientData.descend_pullback, []),
    (``Mettapedia.GraphTheory.Kempe.Identification.QuotientData.connected_fibre,
      [``Mettapedia.GraphTheory.Kempe.Identification.QuotientData.descend_pullback]),
    (``Mettapedia.GraphTheory.Kempe.OrderedElimination.forward_colourable,
      [``Mettapedia.GraphTheory.Kempe.OrderedElimination.colourable_of_order]),
    (``GrownCapGeometry.old_edges, []),
    (``GrownCapGeometry.planar, []),
    (``GrownCapGeometry.every_input_selects, [``AnnularFoldGeometry.select]),
    (``GrownCapFolds.quotient, [``GrownCapFolds.edge_witness]),
    (``GrownCapFolds.frame_connected,
      [``Mettapedia.GraphTheory.Kempe.Identification.QuotientData.connected_fibre]),
    (``GrownCapFolds.joint_witness,
      [``Mettapedia.GraphTheory.Kempe.OrderedElimination.forward_colourable]),
    (``GrownCapFolds.native_witness,
      [``Mettapedia.GraphTheory.Kempe.OrderedElimination.forward_colourable]),
    (``GrownCapRepair.through_join,
      [``GrownCapFolds.joint_witness, ``GrownCapFolds.frame_connected]),
    (``GrownCapRepair.connected,
      [``GrownCapGeometry.every_input_selects, ``GrownCapFolds.native_witness,
       ``GrownCapRepair.through_join]),
    (``GrownCapRepair.every_input_history, [``GrownCapRepair.connected]),
    (``GrownCapRepair.native_colourable, [``GrownCapFolds.native_witness])]
  let forbidden : List Name := [
    `sorryAx, `Lean.ofReduceBool, `FourColor.Bulk, `FourColor.Reduce,
    `FourColor.fourColorTheorem, `FourColor.Complete, `FourColor.CompositionalComplete,
    `FourColor.reducibility, `FourColor.coversRec,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `Mettapedia.GraphTheory.FourColor.StoppedRowCommandConsumers]
  let mut inspected : NameSet := {}
  for (root, required) in roots do
    let mut seen : NameSet := {}
    let mut todo := [root]
    while !todo.isEmpty do
      let name := todo.head!
      todo := todo.tail!
      if !seen.contains name then
        seen := seen.insert name
        inspected := inspected.insert name
        if let some info := env.find? name then
          todo := info.getUsedConstantsAsSet.toList ++ todo
    for name in required do
      unless seen.contains name do
        throwError m!"Required dependency {name} is absent from {root}"
    for name in seen.toList do
      if forbidden.any (·.isPrefixOf name) then
        throwError m!"Forbidden dependency in {root}: {name}"
    let axioms ← liftCoreM <| collectAxioms root
    for name in axioms do
      unless allowed.contains name do
        throwError m!"Unexpected axiom in {root}: {name}"
    logInfo m!"Audited {root}: {axioms.toList}"
  logInfo m!"Grown cap repair: {roots.length} roots; \
    {inspected.toList.length} declarations in the combined dependency closure; \
    complete Four Colour, bulk repair data and fixed source colour words absent."
