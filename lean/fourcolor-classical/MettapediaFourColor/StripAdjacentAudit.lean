import MettapediaFourColor.StripAdjacentExample
import Lean.Util.CollectAxioms

namespace FourColor.StripAdjacentAudit

open Lean Elab Command FourColor

run_cmd do
  let env ← getEnv
  let contracts : List (Name × List Name) := [
    (``SimpleGraph.KempeAdjacentRelease.pair_closed, []),
    (``SimpleGraph.KempeAdjacentRelease.second,
      [``SimpleGraph.KempeAdjacentRelease.pair_closed]),
    (``SimpleGraph.KempeAdjacentRelease.endpoint,
      [``SimpleGraph.KempeSeparatedChains.Certificate.swap_apply]),
    (``SimpleGraph.KempeAdjacentRelease.history,
      [``Mettapedia.GraphTheory.FourColor.KempeChainCertificate.Step.switch]),
    (``SimpleGraph.KempeAdjacentRelease.shared_vertex,
      [``SimpleGraph.KempeSeparatedChains.Certificate.component_mem]),
    (``StripAdjacentReconstruction.spine_colours, []),
    (``StripAdjacentReconstruction.first_members, []),
    (``StripAdjacentReconstruction.release_guards,
      [``StripAdjacentReconstruction.first_members]),
    (``StripAdjacentReconstruction.sole_two, []),
    (``StripAdjacentReconstruction.second,
      [``StripAdjacentReconstruction.release_guards, ``StripAdjacentReconstruction.sole_two,
       ``SimpleGraph.KempeAdjacentRelease.second]),
    (``StripAdjacentReconstruction.second_boundary,
      [``StripAdjacentReconstruction.first_boundary]),
    (``StripAdjacentReconstruction.whole_repair,
      [``StripAdjacentReconstruction.second_boundary, ``PatchBoundaryGluing.reconstruct,
       ``StripJointPrefixTransport.project_history, ``StripSpinePreparation.lift]),
    (``StripAdjacentExample.planar, [``GraphTriangulationEuler.planar_iff_balance]),
    (``StripAdjacentExample.core_stars, []),
    (``StripAdjacentExample.source_faces, []),
    (``StripAdjacentExample.connections,
      [``SimpleGraph.KempeSeparatedChains.Certificate.component_mem]),
    (``StripAdjacentExample.moves_twice,
      [``SimpleGraph.KempeSeparatedChains.Certificate.swap_apply]),
    (``StripAdjacentExample.reconstructed, [``StripAdjacentReconstruction.whole_repair]),
    (``StripAdjacentExample.actual_repair,
      [``StripAdjacentExample.reconstructed, ``StripJointPrefixTransport.project_history])]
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
  logInfo m!"Overlapping physical components, joint reconstruction and actual consumers: {contracts.length} roots; {all.toList.length} declarations."

end FourColor.StripAdjacentAudit
