import MettapediaFourColor.JointEdgeSwitchExample
import Lean.Util.CollectAxioms

open Lean Elab Command FourColor.JointEdgeSwitch FourColor.JointEdgeSwitchExample

run_cmd do
  let env ← getEnv
  let roots := [``integrates_iff, ``gradient_unique, ``colouring_iff,
    ``pointwise_translation, ``physical_of_translation, ``physical_exchange,
    ``closed_iff_even, ``physical_exchange_of_even,
    ``outer_even_both_holes_odd, ``no_single_field, ``joint_physical]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.Bulk,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.reducible_all,
    `FourColor.reducibility, `FourColor.DiamondProfileData,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut all : NameSet := {}
  for root in roots do
    let mut todo := [root]
    let mut seen : NameSet := {}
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
    if root == ``physical_exchange then
      for needed in [``physical_of_translation, ``pointwise_translation,
          ``SimpleGraph.Coloring.component_changed_of_pointwise_swap,
          ``Mettapedia.GraphTheory.FourColor.KempeChainCertificate.nonempty_history_iff] do
        unless seen.contains needed do
          throwError m!"Missing physical component reconstruction in {root}: {needed}"
    if root == ``joint_physical then
      for needed in [``physical_exchange, ``joint_edges, ``gradient_unique] do
        unless seen.contains needed do
          throwError m!"Missing joint reconstruction in {root}: {needed}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Joint edge exchange: {roots.length} roots; {all.toList.length} declarations."
