import Mettapedia.GraphTheory.FourColor.CappedCorridorLocalDeletion
import Lean.Util.CollectAxioms

/-! Audit the literal surviving-star surgery, ordered seam and capped
family consumers. Complete Four Colour endpoints and tube stabilization
certificates are excluded from each dependency closure. -/

open Lean Elab Command
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let roots : List (Name × List Name) := [
    (``SerialTwoRowDeletion.RetainedStars.comp, []),
    (``SerialTwoRowDeletion.appended_rotation, []),
    (``SerialTwoRowDeletion.originalDart_injective, []),
    (``SerialTwoRowDeletion.originalDart_incidence,
      [``SerialTwoRowDeletion.larger_incidence, ``SerialTwoRowDeletion.smaller_incidence]),
    (``SerialTwoRowDeletion.originalDart_rotation,
      [``SerialTwoRowDeletion.larger_rotation, ``SerialTwoRowDeletion.smaller_rotation]),
    (``SerialTwoRowDeletion.originalDart_complete,
      [``SerialTwoRowDeletion.originalDart_incidence]),
    (``SerialTwoRowDeletion.seamMate_involutive, []),
    (``SerialTwoRowDeletion.seamMate_fixfree, []),
    (``SerialTwoRowDeletion.smaller_pairing, [``SerialTwoRowDeletion.seamMate]),
    (``SerialTwoRowDeletion.originalDart_pairing,
      [``SerialTwoRowDeletion.retained_pairing, ``SerialTwoRowDeletion.smaller_pairing]),
    (``SerialTwoRowDeletion.prefix_right_mate, []),
    (``SerialTwoRowDeletion.exterior_right_mate, []),
    (``SerialTwoRowDeletion.rightSeam_mate_deleted,
      [``SerialTwoRowDeletion.prefix_right_mate, ``SerialTwoRowDeletion.exterior_right_mate]),
    (``SerialTwoRowDeletion.originalDart_retained_edge,
      [``SerialTwoRowDeletion.rightSeam_mate_deleted, ``SerialTwoRowDeletion.originalDart_pairing]),
    (``SerialTwoRowDeletion.retainedStars,
      [``SerialTwoRowDeletion.originalDart_complete, ``SerialTwoRowDeletion.originalDart_retained_edge]),
    (``SerialTwoRowDeletion.vertex_loss, []),
    (``CappedCorridor.local_deletion_stars,
      [``SerialTwoRowDeletion.retainedStars, ``CappedCorridor.literal_two_ring_extension]),
    (``CappedCorridor.local_reduction,
      [``CappedCorridor.local_deletion_stars, ``CappedCorridor.successor_branch]),
    (``CappedCorridor.local_deletion_twice,
      [``CappedCorridor.local_deletion_stars, ``SerialTwoRowDeletion.RetainedStars.comp]),
    (``CappedCorridor.local_family_coverage,
      [``CappedCorridor.local_deletion_stars, ``CappedCorridor.closed_family_coverage])]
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
  logInfo m!"Literal two-row deletion: {roots.length} roots; \
    {inspected.toList.length} declarations in the combined dependency closure; \
    complete classical theorem and finite stabilization certificates absent."
