import Mettapedia.GraphTheory.FourColor.KempeDefectObservationNative
import Lean.Util.CollectAxioms

/-! Audit complete defect observations and their literal incidence consumer.
The retained observation grows with the exterior. No bounded-state,
successful Kempe-selection or geometric coverage theorem is asserted. -/

open Lean Elab Command Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let roots : List (Name × List Name) := [
    (``KempeDefectObservation.star_eq_of_spin_and_slot, []),
    (``KempeDefectObservation.propagate,
      [``KempeDefectObservation.star_eq_of_spin_and_slot]),
    (``KempeDefectObservation.stars_eq_of_connected,
      [``KempeDefectObservation.propagate]),
    (``KempeDefectObservation.field_eq_of_connected,
      [``KempeDefectObservation.stars_eq_of_connected]),
    (``KempeDefectObservationNative.parent_law, []),
    (``KempeDefectObservationNative.reachable_root,
      [``KempeDefectObservationNative.parent_law]),
    (``KempeDefectObservationNative.connected,
      [``KempeDefectObservationNative.reachable_root]),
    (``KempeDefectObservationNative.internal_star_slots, []),
    (``KempeDefectObservationNative.star_covers, []),
    (``KempeDefectObservationNative.shared_star_edge,
      [``KempeDefectObservationNative.internal_star_slots]),
    (``KempeDefectObservationNative.star_proper,
      [``KempeDefectCutLaw.star_distinct, ``KempeDefectCutLawNative.star_data]),
    (``KempeDefectObservationNative.colouring_eq_of_root_and_defects,
      [``KempeDefectObservation.field_eq_of_connected,
       ``KempeDefectObservationNative.connected,
       ``KempeDefectObservationNative.shared_star_edge,
       ``KempeDefectObservationNative.star_covers,
       ``KempeDefectObservationNative.star_proper]),
    (``KempeDefectObservationNative.observation_injective,
      [``KempeDefectObservationNative.colouring_eq_of_root_and_defects])]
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
        throwError m!"Missing reconstruction dependency in {root}: {name}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
  logInfo m!"Kempe defect observation: {roots.length} roots; {all.toList.length} declarations; \
    complete connected-star propagation and literal internal/port colouring reconstruction. \
    Observation width and successful class selection are separate obligations."
