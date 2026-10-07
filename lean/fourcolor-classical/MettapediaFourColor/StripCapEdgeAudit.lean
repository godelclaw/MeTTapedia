import MettapediaFourColor.StripCapEdgeExample
import Lean.Util.CollectAxioms

/-! # Dependency audit for the geometric cap-edge repair -/

open Lean Elab Command
namespace FourColor.StripCapEdgeAudit

run_cmd do
  let env ← getEnv
  let contracts : List (Name × List Name) := [
    (``StripCapEdgeRelease.core_valid, [``StripCapEdgeRelease.coreColour,
      ``StripCapEdgeRelease.repaired, ``StripResponseSummary.ValidCore]),
    (``StripCapEdgeRelease.excludes_one, [``StripCapEdgeRelease.Shell.adjacent,
      ``StripCapEdgeRelease.Shell.boundary, ``StripCapEdgeRelease.boundary]),
    (``StripCapEdgeRelease.isolated_edge, [``StripCapEdgeRelease.excludes_one,
      ``Finset.eq_of_subset_of_card_le]),
    (``StripCapEdgeRelease.repair, [``StripCapEdgeRelease.isolated_edge,
      ``SimpleGraph.KempeSeparatedChains.Certificate.step,
      ``SimpleGraph.KempeSeparatedChains.Certificate.swap_apply,
      ``StripCapEdgeRelease.core_valid, ``StripSourceExtension.colouring]),
    (``StripCapEdgeReconstruction.whole_repair, [``StripCapEdgeRelease.repair,
      ``PatchBoundaryGluing.reconstruct, ``Fintype.card_lt_of_injective_of_notMem]),
    (``StripCapEdgeExample.shell, [``StripCapEdgeExample.shellPoint,
      ``StripSixPhaseExample.exterior]),
    (``StripCapEdgeExample.degree_bounds, [``StripSixPhaseExample.exterior]),
    (``StripSixPhaseExample.minimum_degree, [``StripSixPhaseExample.degree_eq]),
    (``StripCapEdgeExample.whole_repair, [``StripCapEdgeReconstruction.whole_repair,
      ``StripCapEdgeExample.shell, ``StripCapEdgeExample.degree_bounds,
      ``StripSixPhaseExample.planar])]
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
  logInfo m!"Geometric cap-edge repair: {contracts.length} roots; {all.toList.length} declarations."

end FourColor.StripCapEdgeAudit
