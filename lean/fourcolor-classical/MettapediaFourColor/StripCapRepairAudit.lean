import MettapediaFourColor.StripCapReconstruction
import Lean.Util.CollectAxioms

open Lean Elab Command FourColor

run_cmd do
  let env ← getEnv
  let contracts : List (Name × List Name) := [
    (``StripPinchedRepair.no_core, [``StripResponseSummary.ValidCore]),
    (``StripPinchedRepair.input_nonextension, [``StripPinchedRepair.no_core]),
    (``StripPinchedRepair.ready_coclosure,
      [``StripSymbolicRepair.direct_coclosure, ``StripSymbolicRepair.source_repair,
        ``StripSymbolicRepair.majority_coclosure, ``StripSymbolicRepair.residual_repair]),
    (``StripPinchedRepair.select, [``KempeIntervalMatching.possible]),
    (``StripPinchedRepair.source_repair,
      [``KempeRetainedMatching.two_anchor_coclosure, ``StripPinchedRepair.select,
        ``StripPinchedRepair.ready_coclosure]),
    (``StripPinchedRepair.boundary_repair, [``StripPinchedRepair.source_repair]),
    (``StripCrossCapRepair.pinched_coclosure, [``StripPinchedRepair.boundary_repair]),
    (``StripCrossCapRepair.select, [``KempeIntervalMatching.possible]),
    (``StripCrossCapRepair.source_repair,
      [``KempeRetainedMatching.two_anchor_coclosure, ``StripCrossCapRepair.select,
        ``StripCrossCapRepair.pinched_coclosure]),
    (``StripCrossCapRepair.original_repair,
      [``StripCrossCapRepair.source_repair, ``StripCrossCapRepair.original_trace]),
    (``StripCapReconstruction.compatible,
      [``GraphTraceAlignment.align, ``KempeBoundarySplit.GraphTrace]),
    (``StripCapReconstruction.pinched_compatible,
      [``StripPinchedRepair.boundary_repair, ``StripCapReconstruction.compatible]),
    (``StripCapReconstruction.cross_compatible,
      [``StripCrossCapRepair.original_repair, ``StripCapReconstruction.compatible]),
    (``StripCapReconstruction.cross_disk_compatible,
      [``PlanarGraphBoundaryClosure.rotation_closed, ``StripCapReconstruction.cross_compatible])]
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
  logInfo m!"Variable-cap repair: {contracts.length} roots; {all.toList.length} declarations."
