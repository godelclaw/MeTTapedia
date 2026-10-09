import Mettapedia.GraphTheory.FourColor.FullereneL0Geometry
import Lean.Util.CollectAxioms

/-! Audit the literal L₀ pieces, strict geometric decrease, failed universal
fixed-boundary contract and symbolic joint reconstruction. No source colouring
table or complete Four Colour endpoint may enter these roots. -/

open Lean Elab Command
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let roots : List (Name × List Name) := [
    (``FullereneL0ColourContract.proper_iff_vertex_triples, []),
    (``FullereneL0ColourContract.new_proper_iff, []),
    (``FullereneL0ColourContract.extension_seed,
      [``FullereneL0ColourContract.triple_third]),
    (``FullereneL0ColourContract.oldFailedWitness,
      [``FullereneL0ColourContract.failed_old_proper]),
    (``FullereneL0ColourContract.new_failed_empty,
      [``FullereneL0ColourContract.failed_seeds, ``FullereneL0ColourContract.extension_seed]),
    (``FullereneL0ColourContract.no_universal_fixed_boundary_cell,
      [``FullereneL0ColourContract.oldFailedWitness, ``FullereneL0ColourContract.new_failed_empty]),
    (``FullereneL0ColourContract.joint_cell,
      [``FullereneL0ColourContract.joint_new_proper]),
    (``FullereneL0Geometry.same_return,
      [``FullereneL0Geometry.tree_return, ``FullereneL0Geometry.pentagons_return]),
    (``FullereneL0Geometry.same_mass,
      [``FullereneL0Geometry.tree_faces, ``FullereneL0Geometry.pentagons_faces]),
    (``FullereneL0Geometry.tree_connected, []),
    (``FullereneL0Geometry.joint_open_colour,
      [``FullereneL0ColourContract.joint_new_proper]),
    (``FullereneL0Geometry.joint_reconstruction,
      [``OpenTangleClosedWitness.glueOpen, ``FullereneL0Geometry.joint_open_colour]),
    (``FullereneL0Geometry.reconstruct_smaller_colouring,
      [``OpenTangleClosedWitness.restrictOpen, ``FullereneL0Geometry.joint_reconstruction]),
    (``FullereneL0Geometry.smaller_geometry,
      [``OpenTangleReplacementClass.mapClass, ``FullereneL0Geometry.same_return,
        ``FullereneL0Geometry.same_mass])]
  let forbidden : List Name := [
    `FourColor, `MettapediaFourColor, `AutoBooks, `Lean.ofReduceBool, `sorryAx,
    `Mettapedia.GraphTheory.Basic,
    `Mettapedia.GraphTheory.FourColor.CubicRotationByteCertificate,
    `Mettapedia.GraphTheory.FourColor.StoppedResidualJointRepair,
    `Mettapedia.GraphTheory.FourColor.ResidualInteriorStopping,
    `Mettapedia.GraphTheory.FourColor.GoertzelV24ThetaPresentationCounterexample,
    `Mettapedia.GraphTheory.FourColor.SourceReconstructionClassical]
  let mut inspected : NameSet := {}
  for (root,required) in roots do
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
  logInfo m!"L₀ contract: {roots.length} roots; {inspected.toList.length} declarations \
    in the combined dependency closure; literal cubic geometry and four-vertex \
    decrease, sixteen-seed fixed-boundary obstruction and symbolic joint \
    reconstruction checked; complete colouring endpoints and source tables absent."
