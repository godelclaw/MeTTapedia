import MettapediaFourColor.StripTriangleBlockingExample
import Lean.Util.CollectAxioms

namespace FourColor.StripTriangleBlockingAudit

open Lean Elab Command FourColor

run_cmd do
  let env ← getEnv
  let contracts : List (Name × List Name) := [
    (``SimpleGraph.BinaryConstraints.JointTriangle.no_close_iff, [``SimpleGraph.BinaryConstraints.JointTriangle.Blocks, ``SimpleGraph.BinaryConstraints.JointTriangle.Close]),
    (``SimpleGraph.BinaryConstraints.JointTriangle.close_iff_unblocked, [``SimpleGraph.BinaryConstraints.JointTriangle.no_close_iff]),
    (``SimpleGraph.BinaryConstraints.JointTriangle.blocks_antitone, [``SimpleGraph.BinaryConstraints.JointTriangle.Blocks]),
    (``SimpleGraph.BinaryConstraints.JointTriangle.two_blockers_iff, [``SimpleGraph.BinaryConstraints.JointTriangle.Blocks]),
    (``SimpleGraph.BinaryConstraints.JointTriangle.close_of_three, [``SimpleGraph.BinaryConstraints.JointTriangle.two_blockers_iff]),
    (``SimpleGraph.BinaryConstraints.JointTriangle.failure_cases, [``SimpleGraph.BinaryConstraints.JointTriangle.two_blockers_iff]),
    (``StripTriangleBlocking.prefix_iff, [``StripPartialColouring.ValidExcept, ``StripResponseSummary.r4]),
    (``StripTriangleBlocking.terminal_iff_close, [``SimpleGraph.BinaryConstraints.JointTriangle.Close, ``StripResponseSummary.r5]),
    (``StripTriangleBlocking.graphTrace_iff_close, [``StripSourceExtension.terminal_iff_graphTrace]),
    (``StripTriangleBlocking.terminal_failure, [``SimpleGraph.BinaryConstraints.JointTriangle.no_close_iff]),
    (``StripTriangleBlocking.rigid_pair, [``SimpleGraph.BinaryConstraints.JointTriangle.two_blockers_iff]),
    (``StripTriangleBlocking.failure_cases, [``SimpleGraph.BinaryConstraints.JointTriangle.failure_cases, ``StripPartialColouring.avoid_spec]),
    (``StripTriangleBlocking.unblocked_of_prefix, [``StripTriangleBlocking.prefix_iff]),
    (``StripTriangleBlocking.source_selected, [``StripResponseSummary.terminal_iff, ``StripSourceExtension.colouring]),
    (``StripTriangleBlocking.reconstruct, [``PatchBoundaryGluing.reconstruct, ``StripTriangleBlocking.source_selected]),
    (``StripTriangleBlocking.counterexample_blockers, [``StripTriangleBlocking.reconstruct]),
    (``StripTriangleBlockingExample.table_checked, [``StripSourceDecision.t4]),
    (``StripTriangleBlockingExample.available_exact, [``StripResponseSummary.unary]),
    (``StripTriangleBlockingExample.seven_witness, [``StripTriangleBlocking.prefix_iff]),
    (``StripTriangleBlockingExample.blocked, [``StripTriangleBlockingExample.retained_exact]),
    (``StripTriangleBlockingExample.no_source_trace, [``StripResponseSummary.no_trace]),
    (``StripTriangleBlockingExample.neighbour_selected, [``StripTriangleBlocking.unblocked_of_prefix]),
    (``StripTriangleBlockingExample.repaired_lists, [``StripNeighbourRepair.after_lists]),
    (``StripTriangleBlockingExample.reconstructed, [``StripTriangleBlocking.reconstruct, ``StripTriangleBlockingExample.neighbour_selected]),
    (``StripNeighbourExample.planar, [``GraphTriangulationEuler.planar_iff_balance]),
    (``StripNeighbourExample.smaller_geometry, [``StripFoldSurgery.induction_geometry]),
    (``StripNeighbourExample.strict_darts, [``StripFoldSurgery.strict_darts]),
    (``StripNeighbourExample.supplied_input, [``StripFoldSurgery.exteriorColour])]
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
  logInfo m!"Joint triangle blocking and ambient reconstruction: {contracts.length} roots; {all.toList.length} declarations."

end FourColor.StripTriangleBlockingAudit
