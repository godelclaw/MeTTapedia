import Mettapedia.GraphTheory.FourColor.L0ExchangeProgress
import Lean.Util.CollectAxioms

/-! Audit of endpoint parity, actual one-switch unlocking, and the
compatible continuation of the saved escaping exchange. -/

open Lean Elab Command Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let roots : List (Name × List Name) := [
    (``L0EndPortRigidity.canonical_of_middle, []),
    (``L0EndPortRigidity.proper_rechoice_not_ready,
      [``L0EndPortRigidity.canonical_of_middle,
       ``GoertzelV24PortTangleCutParity.sum_boundaryWord_eq_zero]),
    (``L0EndPortRigidity.successful_history_changes_middle,
      [``L0EndPortRigidity.proper_rechoice_not_ready]),
    (``L0EndPortRigidity.switch_not_ready,
      [``L0EndPortRigidity.proper_rechoice_not_ready]),
    (``L0EndPortRigidity.witness_rechoice_not_ready,
      [``L0EndPortRigidity.proper_rechoice_not_ready]),
    (``L0CanonicalObstruction.physical_mate_mismatch_ready,
      [``L0CanonicalObstruction.physical_mate_forced_of_no_single_switch]),
    (``L0CanonicalExchangeLocks.exchange_mate_mismatch_ready,
      [``L0CanonicalExchangeLocks.exchange_mate_forced_of_no_single_switch]),
    (``L0ExchangeProgress.mate_mismatch_ready,
      [``L0CanonicalObstruction.physical_mate_mismatch_ready,
       ``L0CanonicalExchangeLocks.exchange_mate_mismatch_ready]),
    (``L0ExchangeProgress.unlocked_repair,
      [``L0ExchangeProgress.mate_mismatch_ready,
       ``L0RimCoclosure.prefix_ready_repair]),
    (``L0ExchangeProgress.witness_unlocked_repair,
      [``L0ExchangeProgress.unlocked_repair]),
    (``L0ExchangeProgress.GrowingExample.component_membership,
      [``SimpleGraph.Coloring.kempe_component_iff_mem_chain]),
    (``L0ExchangeProgress.GrowingExample.component_ports,
      [``L0ExchangeProgress.GrowingExample.component_membership]),
    (``L0ExchangeProgress.GrowingExample.repair_history,
      [``L0SourceParityReturnObstruction.actual_step,
       ``L0UnionConfinementObstruction.actual_exterior_step,
       ``L0ExchangeProgress.GrowingExample.actual_finishing_step]),
    (``L0ExchangeProgress.GrowingExample.literal_reconstruction,
      [``L0ExchangeProgress.GrowingExample.rim_extension,
       ``L0RimCoclosure.literal_rim])]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let forbidden : List Name := [
    `sorryAx, `Lean.ofReduceBool, `FourColor, `MettapediaFourColor,
    `Mettapedia.GraphTheory.Basic,
    `Mettapedia.GraphTheory.FourColor.SourceReconstructionClassical,
    `Mettapedia.GraphTheory.FourColor.WheelRepairData,
    `Mettapedia.GraphTheory.FourColor.ExceptionalRepairData]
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
  logInfo m!"L0 exchange progress: {roots.length} roots; {all.toList.length} declarations; \
    standard axioms only. Fixing four middle ports prevents direct finishing. \
    A wrong actual mate supplies one finishing switch and literal rim reconstruction; \
    the saved escaping exchange has a compatible continuation. No original \
    configuration certificates, P2 law, complete Four Colour theorem or bulk \
    repair data is used. Geometric supply of unlock-or-strict-descent remains open."
