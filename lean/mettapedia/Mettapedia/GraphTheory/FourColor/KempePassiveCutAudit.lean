import Mettapedia.GraphTheory.FourColor.L0FacialPreparation
import Lean.Util.CollectAxioms

/-! Dependency audit for geometric passive phases, their exact defect
accounting, and a literal compatible hexagonal preparation. -/

open Lean Elab Command Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let roots : List (Name × List Name) := [
    (``KempePassiveCut.at_vertex, []),
    (``KempePassiveCut.assignment_proper, [``KempePassiveCut.at_vertex]),
    (``KempePassiveCut.avoiding,
      [``SimpleGraph.Coloring.avoiding_of_pointwise_swap,
       ``KempePassiveCut.assignment_proper]),
    (``KempePassiveCut.physical,
      [``KempeChainCertificate.nonempty_history_iff]),
    (``KempePassiveCut.orientation_phase,
      [``KempeDefectCutLaw.cyclicOrientation_swap,
       ``KempePassiveCut.at_vertex]),
    (``KempePassiveCut.phase_count,
      [``KempeDefectCutLaw.count_flip,
       ``KempePassiveCut.orientation_phase]),
    (``KempePassiveCut.strictly_decreases,
      [``KempePassiveCut.physical, ``KempePassiveCut.phase_count]),
    (``KempePassiveCut.minimum_cut_bound,
      [``KempePassiveCut.physical, ``KempePassiveCut.phase_count]),
    (``L0FacialPreparation.crossing_geometry, []),
    (``L0FacialPreparation.face_passive,
      [``L0FacialPreparation.crossing_geometry]),
    (``L0FacialPreparation.minimum_face_bound,
      [``L0FacialPreparation.face_passive, ``KempePassiveCut.minimum_cut_bound]),
    (``L0FacialPreparation.prepared_eq_phase, []),
    (``L0FacialPreparation.preparation_avoids_boundary,
      [``KempePassiveCut.avoiding, ``L0FacialPreparation.prepared_eq_phase]),
    (``L0FacialPreparation.preparation_is_actual, []),
    (``L0FacialPreparation.following_is_actual, []),
    (``L0FacialPreparation.physical_repair,
      [``KempePassiveCut.physical, ``L0FacialPreparation.face_passive,
       ``L0FacialPreparation.following_is_actual]),
    (``L0FacialPreparation.two_switch_history,
      [``L0FacialPreparation.preparation_is_actual,
       ``L0FacialPreparation.following_is_actual]),
    (``L0FacialPreparation.compatible_reconstruction,
      [``L0FacialPreparation.physical_repair,
       ``L0FacialPreparation.path_input, ``L0FacialPreparation.literal_rim]),
    (``L0FacialPreparation.literal_costs, [])]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let forbidden : List Name := [
    `sorryAx, `Lean.ofReduceBool, `FourColor, `MettapediaFourColor,
    `Mettapedia.GraphTheory.Basic,
    `Mettapedia.GraphTheory.FourColor.SourceReconstructionClassical,
    `Mettapedia.GraphTheory.FourColor.L0SignedCountObstruction]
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
        throwError m!"Missing geometric dependency in {root}: {name}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
  logInfo m!"Passive cut: {roots.length} roots; {all.toList.length} declarations; \
    actual closed preparation, uniform region cost and literal compatible rim reconstruction. \
    No complete Four Colour theorem, catalogue certificate or global successful selector."
