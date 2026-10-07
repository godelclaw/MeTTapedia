import MettapediaFourColor.StripQueryObstruction
import Lean.Util.CollectAxioms

/-! # Dependency audit for the high-port obstruction and adaptive repair -/

open Lean Elab Command
namespace FourColor.StripQueryObstructionAudit

run_cmd do
  let env ← getEnv
  let contracts : List (Name × List Name) := [
    (``SimpleGraph.Coloring.read_on_active_chain,
      [``SimpleGraph.Coloring.changed_of_active_adj]),
    (``StripHighPortExample.planar,
      [``GraphTriangulationEuler.planar_iff_balance, ``StripHighPortExample.triangular]),
    (``StripHighPortExample.port_seven, [``StripHighPortExample.degree_eq]),
    (``StripHighPortExample.source_covers, []),
    (``StripHighPortExample.source_faces, []),
    (``StripHighPortExample.not_original_component,
      [``SimpleGraph.Coloring.mem_kempeComponentSet_of_adj, ``StripHighPortExample.newly_closed]),
    (``StripHighPortExample.stale_invalid, []),
    (``StripHighPortExample.repair,
      [``SimpleGraph.KempeSeparatedChains.Certificate.step,
       ``StripHighPortExample.first_eq, ``StripHighPortExample.reread_eq,
       ``StripHighPortExample.corner_eq]),
    (``StripHighPortExample.reconstructed,
      [``PatchBoundaryGluing.reconstruct, ``StripHighPortExample.source_covers,
       ``StripSourceExtension.colouring]),
    (``StripQueryObstruction.readback,
      [``SimpleGraph.Coloring.read_on_active_chain,
       ``StripQueryObstruction.chains_checked, ``StripQueryObstruction.covers_checked]),
    (``StripQueryObstruction.compact_readback,
      [``StripQueryObstruction.readback, ``StripQueryObstruction.label_bound]),
    (``StripQueryObstruction.preparation_options,
      [``StripQueryObstruction.corners_admissible]),
    (``StripQueryObstruction.no_static_repair,
      [``StripQueryObstruction.compact_readback, ``StripQueryObstruction.preparation_options,
       ``StripQueryObstruction.blocked_checked, ``StripSourceDecision.accepts_correct,
       ``StripResponseSummary.valid_of_colouring]),
    (``StripQueryObstruction.adaptive_repair,
      [``StripHighPortExample.reconstructed, ``StripHighPortExample.repair])]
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
  logInfo m!"High-port obstruction and repair: {contracts.length} roots; {all.toList.length} declarations."

end FourColor.StripQueryObstructionAudit
