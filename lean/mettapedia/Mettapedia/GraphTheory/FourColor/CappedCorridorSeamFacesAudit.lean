import Mettapedia.GraphTheory.FourColor.CappedCorridorSeamFaces
import Lean.Util.CollectAxioms

/-! Audit exact six-dart seam cycles and their actual closed-map consumers.
No complete colouring endpoint or finite tube stabilization is consumed. -/

open Lean Elab Command
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let roots : List (Name × List Name) := [
    (``ExactFacialCycle.pow_cycle, []),
    (``ExactFacialCycle.card_of_period_distinct, []),
    (``ExactFacialCycle.card_of_cycle, [``ExactFacialCycle.pow_cycle]),
    (``ZigzagRing.seamCycle_injective, []),
    (``ZigzagRing.seamCycle_step, [``SerialTangleFaceTransfer.serial_phi]),
    (``ZigzagRing.serial_seam_six,
      [``ZigzagRing.seamCycle_injective, ``ZigzagRing.seamCycle_step]),
    (``ZigzagRing.InteriorSix.reindex, [``TwoSidedBoundaryJoint.phi_map]),
    (``CappedCorridor.literal_interior_six,
      [``ExactFacialCycle.card_of_period_distinct]),
    (``CappedCorridor.literal_serial_seam_face,
      [``ZigzagRing.serial_seam_six, ``CappedCorridor.literal_interior_six]),
    (``CappedCorridor.literal_phased_serial_seam_face,
      [``ZigzagRing.serial_seam_six, ``ZigzagRing.InteriorSix.reindex]),
    (``CappedCorridor.tube_internal_six,
      [``ZigzagRing.serial_seam_six, ``ZigzagRing.tube_boundary_three]),
    (``CappedCorridor.map_internal_face,
      [``CappedCorridor.tube_internal_six, ``CappedCorridor.literal_interior_six])]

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
  logInfo m!"Capped corridor seam faces: {roots.length} roots; \
    {inspected.toList.length} declarations in the combined dependency closure; \
    complete classical theorem and finite stabilization certificates absent."
