import MettapediaFourColor.StripAlternatingReconstruction
import Lean.Util.CollectAxioms

open Lean Elab Command FourColor

run_cmd do
  let env ← getEnv
  let contracts : List (Name × List Name) := [
    (``StripSourceDecision.combine_correct,
      [``StripSourceDecision.read_pack, ``StripResponseSummary.join]),
    (``StripSourceDecision.t5_correct,
      [``StripSourceDecision.combine_correct, ``StripResponseSummary.r5]),
    (``StripSourceDecision.accepts_correct, [``StripSourceDecision.t5_correct]),
    (``StripSourceDecision.direct_correct,
      [``StripSourceDecision.accepts_correct, ``StripSymbolicRepair.Direct]),
    (``StripAlternatingGate.word_trace, [``FourColor.trace]),
    (``StripAlternatingGate.select,
      [``StripAlternatingGate.checked, ``KempeAnchorSelection.feasible_reindex,
        ``KempeIntervalMatching.possible]),
    (``StripAlternatingGate.source_repair,
      [``KempeAnchorSelection.coclosure, ``StripAlternatingGate.select,
        ``StripSymbolicRepair.direct_coclosure]),
    (``StripAlternatingGate.boundary_repair, [``StripAlternatingGate.source_repair]),
    (``StripAlternatingEntry.ready_coclosure,
      [``StripPinchedRepair.ready_coclosure, ``StripAlternatingGate.source_repair]),
    (``StripAlternatingEntry.testReady_correct, [``StripSourceDecision.direct_correct]),
    (``StripAlternatingEntry.select,
      [``StripAlternatingEntry.checked, ``KempeAnchorSelection.feasible_reindex,
        ``KempeIntervalMatching.possible]),
    (``StripAlternatingEntry.source_repair,
      [``KempeAnchorSelection.coclosure, ``StripAlternatingEntry.select,
        ``StripAlternatingEntry.ready_coclosure]),
    (``StripAlternatingEntry.boundary_repair, [``StripAlternatingEntry.source_repair]),
    (``StripAlternatingEntry.original_trace, [``StripAlternatingEntry.original]),
    (``StripAlternatingEntry.original_repair,
      [``StripAlternatingEntry.original_trace, ``StripAlternatingEntry.source_repair]),
    (``StripAlternatingReconstruction.compatible,
      [``StripCapReconstruction.compatible, ``StripAlternatingEntry.original_repair,
        ``GraphTraceAlignment.align, ``KempeBoundarySplit.GraphTrace]),
    (``StripAlternatingReconstruction.whole_repair,
      [``StripAlternatingReconstruction.compatible, ``PatchBoundaryGluing.reconstruct,
        ``Fintype.card_lt_of_injective_of_notMem]),
    (``StripAlternatingReconstruction.disk_compatible,
      [``PlanarGraphBoundaryClosure.rotation_closed,
        ``StripAlternatingReconstruction.compatible])]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.Bulk,
    `FourColor.fourColorTheorem, `FourColor.CompositionalComplete,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `FourColor.ResidualSeedRepairData, `FourColor.DiamondProfileData,
    `FourColor.StripSixJointRepair, `FourColor.StripCrossCapRepair]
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
  logInfo m!"Alternating-cap repair: {contracts.length} roots; {all.toList.length} declarations."
