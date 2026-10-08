import Mettapedia.GraphTheory.FourColor.ThreeStepCutTube
import Mettapedia.GraphTheory.FourColor.ZigzagTubePhaseGSLT
import Lean.Util.CollectAxioms

/-! Audit facial supply, repeated strict corridor reduction and compatible
colouring witnesses. Complete Four Colour endpoints and finite tube
stabilization certificates are excluded from the dependency closure. -/

open Lean Elab Command
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let roots : List (Name × List Name) := [
    (``ZigzagRing.phasedTube_accepts,
      [``TwoSidedBoundaryReindex.accepts_reindex]),
    (``ZigzagRing.phasedTube_reconstruct,
      [``ZigzagRing.tube_insert_two, ``ZigzagRing.phasedTube_accepts]),
    (``ZigzagRing.phasedTube_reconstruct_many,
      [``ZigzagRing.phasedTube_reconstruct]),
    (``ZigzagRing.phasedTube_returnCode,
      [``TwoSidedBoundaryJoint.face_reindex, ``ZigzagRing.tube_face_code]),
    (``ZigzagRing.phaseClosed_class,
      [``ZigzagRing.tube_connected_bridgeless,
       ``OpenTanglePortReplacement.euler_eq_iff_mass]),
    (``ZigzagRing.phaseClosed_reconstruct_twice,
      [``ZigzagRing.phaseClosed_reconstruct, ``OpenTangleClosedWitness.replace]),
    (``ZigzagRing.phaseClosed_reconstruct_many,
      [``ZigzagRing.phasedTube_reconstruct_many, ``OpenTangleClosedWitness.replace]),
    (``ZigzagRing.phaseClosed_reduce_twice,
      [``ZigzagRing.phaseClosed_class, ``ZigzagRing.twistedTube_vertex_loss]),
    (``TubeSlab.SlabOf.successive_reductions,
      [``ZigzagRing.phaseClosed_class, ``TubeSlab.SlabOf.reassembled_class]),
    (``TubeSlab.SlabOf.successive_reconstruct,
      [``ZigzagRing.phaseClosed_reconstruct,
       ``ZigzagRing.twistedTube_closed_reconstruct]),
    (``TubeSlab.ZigzagSlab.tube_of_output_hexagons,
      [``TubeSlab.ZigzagSlab.hexagonalNextRow,
       ``TubeSlab.ZigzagSlab.successor_cursor]),
    (``ThreeStepCutRow.Cut.tube_of_depth,
      [``ThreeStepCutRow.Cut.row,
       ``TubeSlab.ZigzagSlab.tube_of_output_hexagons]),
    (``ThreeStepCutRow.Cut.literal_tube_of_depth,
      [``ThreeStepCutRow.Cut.tube_of_depth, ``TubeSlab.Tube.literalSlab]),
    (``ThreeStepCutRow.Cut.two_step_reconstruction_of_depth,
      [``ThreeStepCutRow.Cut.literal_tube_of_depth,
       ``TubeSlab.SlabOf.successive_reductions,
       ``TubeSlab.SlabOf.successive_reconstruct]),
    (``ZigzagTubePhaseGSLT.reconstructionTwice_map,
      [``ZigzagTubePhaseGSLT.reconstructionTwice,
       ``ZigzagTubePhaseGSLT.reconstruction]),
    (``ZigzagTubePhaseGSLT.reconstructionMany,
      [``ZigzagRing.phasedTube_reconstruct_many,
       ``OpenTangleWitnessComposition.nonempty_colourRelation_iff]),
    (``ZigzagTubePhaseGSLT.boundary_predicate_twice,
      [``ZigzagTubePhaseGSLT.inContextTwice,
       ``ZigzagTubePhaseGSLT.reconstructionTwice])]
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
  logInfo m!"Successive corridor reconstruction: {roots.length} roots; \
    {inspected.toList.length} declarations in the combined dependency closure; \
    complete classical theorem and finite stabilization certificates absent."
