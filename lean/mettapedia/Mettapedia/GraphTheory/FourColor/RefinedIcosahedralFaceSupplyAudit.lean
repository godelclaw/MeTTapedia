import Mettapedia.GraphTheory.FourColor.RefinedIcosahedralFaceSupply
import Lean.Util.CollectAxioms

/-! Audit independent source face supply and its literal reduction consumers.
The full ambient geometry and enlarged constructor closure remain open. -/

open Lean Elab Command
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let roots : List (Name × List Name) := [
    (``TriangularRefinementFaces.phi_corner,
      [``TriangularRefinementFaces.phi_boundary, ``TriangularRefinementFaces.turn_last]),
    (``TriangularRefinementFaces.corner_pow,
      [``TriangularRefinementFaces.phi_corner]),
    (``TriangularRefinementFaces.boundary_half_walk,
      [``TriangularRefinementFaces.phi_up_zero,
       ``TriangularRefinementFaces.phi_up_one,
       ``TriangularRefinementFaces.phi_up_two]),
    (``TriangularRefinementFaces.boundary_three,
      [``TriangularRefinementFaces.boundary_half_walk,
       ``TriangularRefinementFaces.phi_boundary]),
    (``TriangularRefinementFaceLengths.corner_card,
      [``TriangularRefinementFaces.corner_pow,
       ``TriangularRefinementFaceLengths.corner_injective]),
    (``TriangularRefinementFaceLengths.boundary_six,
      [``TriangularRefinementFaceLengths.six_card,
       ``TriangularRefinementFaces.boundary_three,
       ``TriangularRefinementFaceLengths.half_step_down]),
    (``TriangularRefinementFaceLengths.down_six,
      [``TriangularRefinementFaceLengths.six_card,
       ``TriangularRefinementFaceLengths.boundary_six]),
    (``TriangularRefinementFaceLengths.short_faces_of_coarse,
      [``TriangularRefinementFaceLengths.corner_card,
       ``TriangularRefinementFaceLengths.boundary_six,
       ``TriangularRefinementFaceLengths.down_six]),
    (``RefinedIcosahedralFaceSupply.coarse_period_five,
      [``TriangularRefinementFaces.coarsePhi, ``RefinedIcosahedralBelt.coarseFlip]),
    (``RefinedIcosahedralFaceSupply.coarse_face_five,
      [``RefinedIcosahedralFaceSupply.coarse_period_five]),
    (``RefinedIcosahedralFaceSupply.short_faces,
      [``TriangularRefinementFaceLengths.short_faces_of_coarse,
       ``RefinedIcosahedralFaceSupply.coarse_face_five]),
    (``RefinedIcosahedralFaceSupply.literal_belt,
      [``RefinedIcosahedralFaceSupply.short_faces,
       ``RefinedIcosahedralContinuation.literal_belt]),
    (``RefinedIcosahedralFaceSupply.supplied_terminal,
      [``RefinedIcosahedralFaceSupply.short_faces,
       ``RefinedCapTerminalColouring.supplied_terminal]),
    (``RefinedIcosahedralFaceSupply.stopped_descent,
      [``RefinedIcosahedralFaceSupply.short_faces,
       ``RefinedCapTerminalReduction.stopped_descent]),
    (``RefinedIcosahedralFaceSupply.native_two_steps,
      [``RefinedIcosahedralFaceSupply.short_faces,
       ``RefinedCapTerminalReduction.native_two_steps])]
  let forbidden : List Name := [
    `sorryAx, `Lean.ofReduceBool, `FourColor, `MettapediaFourColor,
    `Mettapedia.GraphTheory.FourColor.RefinedTerminalPalette,
    `Mettapedia.GraphTheory.FourColor.GoertzelV24FiveTubeExclusion,
    `Mettapedia.GraphTheory.FourColor.ZigzagRing.five_tube_normalize,
    `Mettapedia.GraphTheory.FourColor.ZigzagRing.tube_support_eq,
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
  logInfo m!"Independent refined source faces: {roots.length} roots; \
    {inspected.toList.length} declarations; no complete Four Colour theorem."
