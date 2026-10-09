import Mettapedia.GraphTheory.FourColor.BranchedCutOpenRepair
import Lean.Util.CollectAxioms

/-! Audit the actual smaller map, the obstruction to every whole-map Kempe
history, and the two compatible cut-open switches reconstructing the target.
Complete Four Colour endpoints and unrelated source certificates are absent.
-/

open Lean Elab Command
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let roots : List (Name × List Name) := [
    (``FullereneB00ColourContract.coords_vertex, []),
    (``FullereneB00ColourContract.proper_iff, []),
    (``FullereneB00ColourContract.extension_seed, []),
    (``FullereneB00ColourContract.failed_no_extension,
      [``FullereneB00ColourContract.extension_seed]),
    (``BranchedCutOpenRepair.line_fidelity, []),
    (``BranchedCutOpenRepair.history_palette,
      [``KempePaletteRigidity.history_paletteOrbit]),
    (``BranchedCutOpenRepair.whole_history_no_extension,
      [``BranchedCutOpenRepair.history_palette,
        ``FullereneB00ColourContract.failed_no_extension]),
    (``BranchedCutOpenRepair.selected_component, []),
    (``BranchedCutOpenRepair.actual_switch, []),
    (``BranchedCutOpenRepair.original_exterior_mates, []),
    (``BranchedCutOpenRepair.original_exterior_stars, []),
    (``BranchedCutOpenRepair.original_exterior_colours, []),
    (``BranchedCutOpenRepair.original_port_observation, []),
    (``BranchedCutOpenRepair.replacement_stars, []),
    (``BranchedCutOpenRepair.joined_ports, []),
    (``BranchedCutOpenRepair.complete_source_reading, []),
    (``BranchedCutOpenRepair.retained_exterior_stars, []),
    (``BranchedCutOpenRepair.retained_exterior_mates, []),
    (``BranchedCutOpenRepair.patch_mates, []),
    (``BranchedCutOpenRepair.patch_vertices, []),
    (``BranchedCutOpenRepair.patch_rotation, []),
    (``BranchedCutOpenRepair.seam_mates, []),
    (``BranchedCutOpenRepair.complete_target_reading, []),
    (``BranchedCutOpenRepair.reconstructed_joint_word, []),
    (``BranchedCutOpenRepair.reconstructed_tait, []),
    (``BranchedCutOpenRepair.reconstructed_exterior, []),
    (``BranchedCutOpenRepair.reconstructed_patch, []),
    (``BranchedCutOpenRepair.source_class,
      [``BranchedCutOpenRepair.source_face_count]),
    (``BranchedCutOpenRepair.target_class,
      [``BranchedCutOpenRepair.target_face_count]),
    (``BranchedCutOpenRepair.ten_fewer_vertices, [])]
  let forbidden : List Name := [
    `FourColor, `MettapediaFourColor, `AutoBooks, `Lean.ofReduceBool, `sorryAx,
    `Mettapedia.GraphTheory.Basic,
    `Mettapedia.GraphTheory.FourColor.StoppedResidualJointRepair,
    `Mettapedia.GraphTheory.FourColor.ResidualInteriorStopping,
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
  logInfo m!"Branched cut-open repair: {roots.length} roots; \
    {inspected.toList.length} declarations in the combined dependency closure; \
    literal incidence, geometry, whole-history obstruction, compatible \
    exterior switches and genuine target colouring checked."
