import MettapediaFourColor.BranchedCornerPhysicalRepair
import Lean.Util.CollectAxioms

/-! Audit reconstruction from a specified physical input. The shared profile
remains; independent rank certificates and complete endpoints are excluded. -/

open Lean Elab Command FourColor
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let roots : List (Name × List Name) := [
    (``PhysicalKempeHistory.permuted_history,
      [``Mettapedia.GraphTheory.FourColor.PortTangleKempeHistory.globalSwitch_history]),
    (``PhysicalKempeHistory.reachable_closed,
      [``Mettapedia.GraphTheory.FourColor.PortTangleKempeHistory.boundarySwitch_history,
       ``KempeMatchingChromogram.reconstruct]),
    (``PhysicalKempeHistory.encode_valid,
      [``Mettapedia.GraphTheory.FourColor.GoertzelV24PortTangleCutParity.sum_boundaryWord_eq_zero]),
    (``BranchedCornerPhysicalRepair.repair,
      [``PhysicalKempeHistory.reachable_closed, ``DiamondProfileCertificate.repair]),
    (``BranchedCornerPhysicalRepair.reconstruct_open,
      [``Mettapedia.GraphTheory.FourColor.OpenTangleClosedWitness.glueOpen]),
    (``BranchedCornerPhysicalRepair.reconstruct_vertexSide,
      [``Mettapedia.GraphTheory.FourColor.PhysicalKempeBoundaryGeometry.orderedMate_noncrossing,
       ``GoertzelV24PhysicalKempeNoncrossing.no_distinct_kempe_components_between_boundary_arcs])]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let forbidden : List Name := [
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly, `FourColor.CompositionalComplete,
    `FourColor.reducible_all, `FourColor.reducible_block_0,
    `FourColor.DiamondSplitRepair.base_001, `FourColor.DiamondSplitRepair.base_002,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `Lean.ofReduceBool, `sorryAx]
  let mut inspected : NameSet := {}
  for (root,required) in roots do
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
      if forbidden.any (·.isPrefixOf name) || name.toString.startsWith "FourColor.Bulk.Cfg" ||
          name.toString.startsWith "FourColor.Bulk.Hyb" then
        throwError m!"Forbidden certificate or complete theorem in {root}: {name}"
    for name in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains name do
        throwError m!"Unexpected axiom in {root}: {name}"
  logInfo m!"Branched physical repair: {roots.length} roots; \
    {inspected.toList.length} declarations; reachable exterior histories and closed sewing. \
    Occurrence supply and strict reduction remain separate."
