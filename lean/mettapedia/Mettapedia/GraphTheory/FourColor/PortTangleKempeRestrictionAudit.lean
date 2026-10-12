import Mettapedia.GraphTheory.FourColor.PortTangleKempeRestriction
import Lean.Util.CollectAxioms

/-! Audit physical-history restriction and the literal retained pieces.
Successful replacement selection and geometric occurrence supply are absent. -/

open Lean Elab Command Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let roots : List (Name × List Name) := [
    (``PortTangleKempeRestriction.selected_iff_of_connected, []),
    (``PortTangleKempeRestriction.selected_iff_component_union,
      [``PortTangleKempeRestriction.selected_iff_of_connected]),
    (``PortTangleKempeRestriction.region_restrict₁, []),
    (``PortTangleKempeRestriction.region_restrict₂, []),
    (``PortTangleKempeRestriction.switch_restrict₁, []),
    (``PortTangleKempeRestriction.switch_restrict₂, []),
    (``PortTangleKempeRestriction.history_restrict₁,
      [``PortTangleKempeRestriction.region_restrict₁,
       ``PortTangleKempeRestriction.switch_restrict₁]),
    (``PortTangleKempeRestriction.history_restrict₂,
      [``PortTangleKempeRestriction.region_restrict₂,
       ``PortTangleKempeRestriction.switch_restrict₂]),
    (``PortTangleKempeRestriction.joint_restriction,
      [``PortTangleKempeRestriction.history_restrict₁,
       ``PortTangleKempeRestriction.history_restrict₂,
       ``PortTangleKempeHistory.History.isProper]),
    (``PortTangleKempeRestriction.history_unindex,
      [``PortTangleKempeRestriction.region_unindex,
       ``PortTangleKempeRestriction.switch_unindex]),
    (``PortTangleKempeRestriction.retainedTip_cubic, []),
    (``PortTangleKempeRestriction.retainedPath_cubic, []),
    (``PortTangleKempeRestriction.first_l0_auxiliary_restriction,
      [``PortTangleKempeRestriction.history_restrict₁,
       ``PortTangleKempeRestriction.history_unindex]),
    (``PortTangleKempeRestriction.second_l0_auxiliary_restriction,
      [``PortTangleKempeRestriction.history_restrict₁,
       ``PortTangleKempeRestriction.history_unindex]),
    (``PortTangleKempeRestriction.l0_auxiliary_histories_compose,
      [``PortTangleKempeRestriction.first_l0_auxiliary_restriction,
       ``PortTangleKempeRestriction.second_l0_auxiliary_restriction,
       ``PortTangleKempeHistory.History.trans])]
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
        throwError m!"Missing physical dependency in {root}: {name}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
  logInfo m!"Physical restriction: {roots.length} roots; \
    {all.toList.length} declarations; both incidence restrictions, joint seam \
    and retained-piece consumers. Global L0 selection is not asserted."
