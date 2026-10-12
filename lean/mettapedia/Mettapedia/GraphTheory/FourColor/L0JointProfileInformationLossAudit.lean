import Mettapedia.GraphTheory.FourColor.L0JointProfileInformationLoss
import Lean.Util.CollectAxioms

/-! Audit physical switches and loss of an exact six-port observer update.
The L0 repair contract and planar/fullerene coverage are not asserted. -/

open Lean Elab Command Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let roots : List (Name × List Name) := [
    (``L0JointProfileInformationLoss.cubic_incidence, []),
    (``L0JointProfileInformationLoss.proper, []),
    (``L0JointProfileInformationLoss.old_path_extension, []),
    (``L0JointProfileInformationLoss.same_observation, []),
    (``L0JointProfileInformationLoss.literal_switch,
      [``SimpleGraph.Coloring.swapOnKempeComponent,
       ``SimpleGraph.Coloring.swap_apply_of_chain]),
    (``L0JointProfileInformationLoss.different_after, []),
    (``L0JointProfileInformationLoss.no_deterministic_update,
      [``L0JointProfileInformationLoss.same_observation,
       ``L0JointProfileInformationLoss.literal_switch,
       ``L0JointProfileInformationLoss.different_after,
       ``Mettapedia.GSLT.Core.NonFactorization.NonTrivialFiber.not_factors]),
    (``L0JointProfileInformationLoss.no_two_step_word_update,
      [``L0JointProfileInformationLoss.literal_switch,
       ``KempeBoundaryObservation.rootedSwitch_apply])]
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
  logInfo m!"Six-port information loss: {roots.length} roots; \
    {all.toList.length} declarations; proper fields, actual chain switches, \
    equal initial three-pair observations and unequal two-step words checked."
