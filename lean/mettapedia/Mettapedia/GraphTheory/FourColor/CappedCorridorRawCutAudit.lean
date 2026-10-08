import Mettapedia.GraphTheory.FourColor.CappedCorridorRawCut
import Lean.Util.CollectAxioms

/-! Audit the structural boundary-arc induction and the actual raw cuts
supplied at every family height and after local deletion. No complete
colouring endpoint or tube stabilization certificate is consumed. -/

open Lean Elab Command
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let roots : List (Name × List Name) := [
    (``ZigzagRing.ring_boundary_three, []),
    (``ZigzagRing.serial_boundary_three, []),
    (``ZigzagRing.tube_boundary_three,
      [``ZigzagRing.serial_boundary_three, ``ZigzagRing.ring_boundary_three]),
    (``ZigzagRing.boundary_three_reindex, [``TwoSidedBoundaryJoint.phi_map]),
    (``ZigzagRing.phasedTube_boundary_three,
      [``ZigzagRing.boundary_three_reindex, ``ZigzagRing.tube_boundary_three]),
    (``ZigzagRing.boundary_phi_cube, []),
    (``CappedCorridor.literal_boundary_three, []),
    (``CappedCorridor.literalRawCut,
      [``CappedCorridor.literalOccurrence, ``CappedCorridor.literal_boundary_three]),
    (``CappedCorridor.rawCut,
      [``CappedCorridor.literalRawCut, ``ZigzagRing.phasedTube_boundary_three]),
    (``CappedCorridor.rawCut_order, []),
    (``CappedCorridor.successive_raw_cuts, [``CappedCorridor.rawCut]),
    (``CappedCorridor.raw_cut_cubic_guard,
      [``CappedCorridor.map_class, ``PhysicalForkCodeFaces.cubic3_of]),
    (``CappedCorridor.raw_cut_after_deletion,
      [``CappedCorridor.local_reduction, ``CappedCorridor.rawCut])]
  let forbidden : List Name := [
    `FourColor, `MettapediaFourColor, `Lean.ofReduceBool,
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
        throwError m!"Forbidden dependency in {root}: {name}"
    let axioms ← liftCoreM <| collectAxioms root
    for name in axioms do
      unless allowed.contains name do
        throwError m!"Unexpected axiom in {root}: {name}"
    logInfo m!"Audited {root}: {axioms.toList}"
  logInfo m!"Capped corridor raw cut: {roots.length} roots; \
    {inspected.toList.length} declarations in the combined dependency closure; \
    complete classical theorem and finite stabilization certificates absent."
