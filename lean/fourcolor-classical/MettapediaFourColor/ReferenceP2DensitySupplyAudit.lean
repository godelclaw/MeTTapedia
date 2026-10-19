import MettapediaFourColor.ReferenceP2DensitySupply
import Lean.Util.CollectAxioms

/-! Audit local density supply through actual physical reductions, retaining
the large-face branch and excluding catalogue repairs and complete endpoints. -/

open Lean Elab Command
open FourColor Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let roots : List (Name × List Name) := [
    (``PentagonalNeighbourSupply.exists_flanked_at_face,
      [``PentagonalNeighbourSupply.neighbours_card_index,
       ``PentagonalNeighbourSupply.next_flank, ``PentagonalNeighbourSupply.previous_flank]),
    (``PentagonalNeighbourSupply.exists_flanked_of_three,
      [``PentagonalNeighbourSupply.exists_flanked_at_face]),
    (``DiamondGeometricSupply.classify_flanked_at_edge,
      [``PentagonalNeighbourSupply.next_flank, ``PentagonalNeighbourSupply.last_flank]),
    (``DiamondGeometricSupply.classify_flanked,
      [``DiamondGeometricSupply.classify_flanked_at_edge]),
    (``DiamondGeometricSupply.of_three_neighbours_or_large,
      [``PentagonalNeighbourSupply.exists_flanked_at_face,
       ``DiamondGeometricSupply.classify_flanked_at_edge]),
    (``DiamondGeometricSupply.not_in_minimal,
      [``PentagonalDiamondPatch.Tangle.FaceReduction.recognized,
       ``SixPortTreeReplacement.Embedded.strict_reduction,
       ``MixedDiamondPatch.Tangle.FaceReduction.strict_reduction_of_face_pattern,
       ``JointDiamondPatch.Tangle.FaceClearance.boundary_clear]),
    (``DiamondGeometricSupply.large_neighbour_of_three_minimal,
      [``DiamondGeometricSupply.of_three_neighbours_or_large,
       ``DiamondGeometricSupply.not_in_minimal]),
    (``DiamondGeometricSupply.neighbours_le_two_of_local_bound,
      [``DiamondGeometricSupply.large_neighbour_of_three_minimal]),
    (``ReferenceP2DensitySupply.large_neighbour_at_root,
      [``ReferenceP2Exterior.backed_face_lower, ``ReferenceP2Exterior.backed_face_card,
       ``ReferenceRotationRealization.minimal_graphbacked,
       ``DiamondGeometricSupply.large_neighbour_of_three_minimal])]
  let forbidden : List Name := [
    `sorryAx, `Lean.ofReduceBool, `FourColor.fourColorTheorem,
    `FourColor.reducibility, `FourColor.reducible_all,
    `FourColor.Complete, `FourColor.CompositionalComplete, `FourColor.ClassicalAssembly,
    `FourColor.P2Replay62, `FourColor.coversRec, `FourColor.coversRec_sound,
    `FourColor.DiamondSplitRepair.base_repair, `FourColor.DiamondBoundaryRepair.repair,
    `FourColor.DiamondJointRepair.contract_repair]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut all : NameSet := {}
  for (root, required) in roots do
    let mut seen : NameSet := {}
    let mut todo := [root]
    while !todo.isEmpty do
      let name := todo.head!
      todo := todo.tail!
      if !seen.contains name then
        seen := seen.insert name
        all := all.insert name
        if let some info := env.find? name then
          todo := info.getUsedConstantsAsSet.toList ++ todo
    for name in required do
      unless seen.contains name do
        throwError m!"Missing actual density-supply dependency {name} in {root}"
    for name in seen.toList do
      if forbidden.any (·.isPrefixOf name) || name.toString.startsWith "FourColor.Bulk.Cfg" then
        throwError m!"Forbidden density-supply dependency {name} in {root}"
    let axioms ← liftCoreM <| collectAxioms root
    for name in axioms do
      unless allowed.contains name do
        throwError m!"Unexpected axiom {name} in {root}"
    logInfo m!"Audited {root}: {axioms.toList}"
  logInfo m!"Reference P2 density supply: {roots.length} roots; \
    {all.toList.length} declarations; standard axioms only, \
    no original repair or complete endpoint."
