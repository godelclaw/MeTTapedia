import Mettapedia.GraphTheory.FourColor.SphericalCubicEndpointSimplicity
import Lean.Util.CollectAxioms

/-! Dependency audit of endpoint simplicity from the original map's
spherical cubic geometry and facial lengths. -/

open Lean Elab Command Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let roots : List (Name × List Name) := [
    (``SphericalCubicEndpointSimplicity.parallel_supplies_digonPatch,
      [``RotationSystem.incidentEdges_card_eq_three_of_isCubic]),
    (``SphericalCubicEndpointSimplicity.vertices_not_two,
      [``GoertzelV24FaceOrbitIncidence.sum_card_orbitFaceDarts_eq_card_darts,
       ``RotationSystem.card_darts_eq_three_times_card_vertices,
       ``RotationSystem.card_darts_eq_twice_card_edges]),
    (``SphericalCubicEndpointSimplicity.endpoints_injective,
      [``SphericalCubicEndpointSimplicity.parallel_supplies_digonPatch,
       ``SphericalCubicEndpointSimplicity.vertices_not_two,
       ``RotationSystem.DigonPatchData.mem_pair_of_theta,
       ``RotationSystem.DigonPatchData.hasExactDigonFace_of_twoSided,
       ``GoertzelV24BridgelessFaceTwoSided.BridgelessSphericalCubicMapData.orbitFacesTwoSided])]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let forbidden : List Name := [
    `sorryAx, `Lean.ofReduceBool, `FourColor, `MettapediaFourColor,
    `Mettapedia.GraphTheory.Basic,
    `Mettapedia.GraphTheory.FourColor.SourceReconstructionClassical,
    `Mettapedia.GraphTheory.FourColor.WheelRepairData,
    `Mettapedia.GraphTheory.FourColor.ExceptionalRepairData,
    `Mettapedia.GraphTheory.FourColor.RotationSystem.DigonPatchData.taitColorable_of_theta,
    `Mettapedia.GraphTheory.FourColor.RotationSystem.no_wellFormed_digonPatchData_of_minimal]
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
        if forbidden.any (·.isPrefixOf name) then
          throwError m!"Forbidden dependency in {root}: {name}"
        if let some info := env.find? name then
          todo := info.getUsedConstantsAsSet.toList ++ todo
    for name in required do
      unless seen.contains name do
        throwError m!"Missing load-bearing dependency in {root}: {name}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
  logInfo m!"Spherical cubic endpoint simplicity: {roots.length} roots; \
    {all.toList.length} declarations; standard axioms only. Original \
    bridgeless spherical cubic geometry and facial lengths at least three \
    imply endpoint simplicity. No colouring, minimal-counterexample, \
    supplied digon patch, classical complete theorem or bulk repair data \
    is assumed."
