import Mettapedia.GraphTheory.FourColor.KempeDefectCutLawNative
import Lean.Util.CollectAxioms

/-! Audit the uniform physical cut identity and its literal native consumer.
No global selection, planarity certificate or coverage theorem is asserted. -/

open Lean Elab Command Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let roots : List (Name × List Name) := [
    (``KempeDefectCutLaw.cyclicOrientation_rotate, []),
    (``KempeDefectCutLaw.cyclicOrientation_shared_edge, []),
    (``KempeDefectCutLaw.cyclicOrientation_swap, []),
    (``KempeDefectCutLaw.count_flip, []),
    (``KempeDefectCutLaw.orientation_switch, [``IncidenceKempeSwitch.switch_at_vertex]),
    (``KempeDefectCutLaw.switch_count,
      [``KempeDefectCutLaw.orientation_switch, ``KempeDefectCutLaw.count_flip]),
    (``KempeDefectCutLawNative.star_data, []),
    (``KempeDefectCutLawNative.internal_endpoints, []),
    (``KempeDefectCutLawNative.assignment_proper, []),
    (``KempeDefectCutLawNative.first_is_actual, []),
    (``KempeDefectCutLawNative.second_is_actual, []),
    (``KempeDefectCutLawNative.second_component_members, []),
    (``KempeDefectCutLawNative.second_component_closed,
      [``KempeDefectCutLawNative.second_component_members]),
    (``KempeDefectCutLawNative.physical_history,
      [``KempeDefectCutLawNative.first_is_actual, ``KempeDefectCutLawNative.second_is_actual]),
    (``KempeDefectCutLawNative.first_accounted, [``KempeDefectCutLaw.switch_count]),
    (``KempeDefectCutLawNative.second_accounted, [``KempeDefectCutLaw.switch_count]),
    (``KempeDefectCutLawNative.costs, [])]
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
        throwError m!"Missing physical cut dependency in {root}: {name}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
  logInfo m!"Kempe defect cut law: {roots.length} roots; {all.toList.length} declarations; \
    exact physical component contact, cyclic-star orientation, finite cut accounting, \
    and a complete native incidence history. Successful class selection is open."
