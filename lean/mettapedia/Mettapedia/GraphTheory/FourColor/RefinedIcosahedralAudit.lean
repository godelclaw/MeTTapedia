import Mettapedia.GraphTheory.FourColor.RefinedIcosahedralSeam
import Lean.Util.CollectAxioms

/-! Audit the literal refinement, independently constructed first row,
hexagonal seam and conditional strict-reduction consumers. The global
ambient class remains an input; branched surgery and continuing supply
are not asserted here. -/

open Lean Elab Command
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let roots : List (Name × List Name) := [
    (``TriangularCellSubdivision.flip_involutive, []),
    (``TriangularRefinement.flip_involutive,
      [``TriangularCellSubdivision.flip_involutive]),
    (``TriangularRefinement.map_cubic3, []),
    (``RefinedIcosahedralBelt.rowVertex_injective,
      [``RefinedIcosahedralBelt.decode_row]),
    (``RefinedIcosahedralBelt.row_rung, []),
    (``RefinedIcosahedralBelt.row_next,
      [``RefinedIcosahedralBelt.nextColumn]),
    (``RefinedIcosahedralRow.row,
      [``RefinedIcosahedralRow.boundaryEquiv,
       ``RefinedIcosahedralRow.output_off_row]),
    (``RefinedIcosahedralRow.row_rotation, []),
    (``RefinedIcosahedralSeam.initial_hexagonal,
      [``RefinedIcosahedralSeam.hexagonal_face,
       ``RefinedIcosahedralSeam.six_steps]),
    (``RefinedIcosahedralSeam.initial_vertex_loss,
      [``TubeSlab.SlabOf.wire_vertex_loss]),
    (``RefinedIcosahedralSeam.every_smaller_input,
      [``RefinedIcosahedralRow.row,
       ``TubeSlab.SlabOf.wire_reconstruct]),
    (``RefinedIcosahedralSeam.initial_reduction,
      [``RefinedIcosahedralRow.row,
       ``RefinedIcosahedralSeam.initial_hexagonal,
       ``TubeSlab.ZigzagSlab.constructed_two_row_reduction,
       ``TubeSlab.SlabOf.wire_reconstruct])]
  let forbidden : List Name := [
    `FourColor, `MettapediaFourColor,
    `Mettapedia.GraphTheory.FourColor.GoertzelV24FiveTubeExclusion,
    `Mettapedia.GraphTheory.FourColor.ZigzagRing.five_tube_normalize,
    `Mettapedia.GraphTheory.FourColor.ZigzagRing.tube_support_eq,
    `Mettapedia.GraphTheory.FourColor.ZigzagRing.transfer_adjacent_of_stabilizes,
    `Mettapedia.GraphTheory.FourColor.ZigzagRing.full_transfer_after_word_bound]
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
        throwError m!"Finite stabilization or complete theorem in {root}: {name}"
    let axioms ← liftCoreM <| collectAxioms root
    for name in axioms do
      unless allowed.contains name do
        throwError m!"Unexpected axiom in {root}: {name}"
    logInfo m!"Audited {root}: {axioms.toList}"
  logInfo m!"Refined belt recognition: {roots.length} roots; \
    {inspected.toList.length} declarations in the combined dependency closure; \
    finite stabilization certificates and complete classical theorem absent."
