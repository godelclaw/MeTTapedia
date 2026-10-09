import Mettapedia.GraphTheory.FourColor.FacialTriangleContraction
import Mettapedia.GraphTheory.FourColor.NormalizationNativeBases
import Lean.Util.CollectAxioms

/-!
Audit triangle contraction, its exact exterior readback and the native
tetrahedral and cubical colourings. Constructor occurrence, square class
preservation and unbounded continuation are not asserted here.
-/

open Lean Elab Command Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let roots : List Name := [
    ``FacialTriangleContraction.same_return,
    ``FacialTriangleContraction.same_mass,
    ``FacialTriangleContraction.triangle_connected_bridgeless,
    ``FacialTriangleContraction.triangleColour_proper,
    ``FacialTriangleContraction.smaller_class,
    ``FacialTriangleContraction.vertex_loss,
    ``FacialTriangleContraction.strictly_smaller,
    ``FacialTriangleContraction.every_smaller_input,
    ``NormalizationNativeBases.cubeWitness,
    ``NormalizationNativeBases.cube_colorable,
    ``NormalizationNativeBases.tetrahedron_colorable]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let forbidden : List Name := [
    `FourColor, `MettapediaFourColor, `AutoBooks, `Lean.ofReduceBool, `sorryAx,
    `Mettapedia.GraphTheory.Basic,
    `Mettapedia.GraphTheory.FourColor.SourceReconstructionClassical]
  let mut inspected : NameSet := {}
  for root in roots do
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
    for name in seen.toList do
      if forbidden.any (·.isPrefixOf name) then
        throwError m!"Forbidden dependency in {root}: {name}"
    for name in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains name do
        throwError m!"Unexpected axiom in {root}: {name}"
  let required : List Name := [
    ``OpenTangleInternalReplacement.replacement_structural,
    ``OpenTangleClosedWitness.restrictOpen,
    ``OpenTangleClosedWitness.glueOpen,
    ``FacialTriangleContraction.point_word_proper,
    ``GoertzelV24MinimalTriangleFree.exists_taitEdgeColoring_of_card_eq_four]
  for name in required do
    unless inspected.contains name do
      throwError m!"Missing load-bearing declaration: {name}"
  logInfo m!"Facial normalization: {roots.length} roots; \
    {inspected.toList.length} declarations; class-preserving triangle contraction, \
    every smaller colour input and native terminal colourings."
