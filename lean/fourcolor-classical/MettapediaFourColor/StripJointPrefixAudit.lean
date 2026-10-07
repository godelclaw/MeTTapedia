import MettapediaFourColor.StripJointPrefixExample
import Lean.Util.CollectAxioms

/-! # Dependency audit for joint-prefix witness transport -/

open Lean Elab Command
namespace FourColor.StripJointPrefixAudit

run_cmd do
  let env ← getEnv
  let contracts : List (Name × List Name) := [
    (``StripJointPrefixTransport.project_history,
      [``SimpleGraph.Coloring.mem_kempeClosure_of_pointwise_swap,
       ``Mettapedia.GraphTheory.FourColor.KempeChainCertificate.nonempty_history_iff]),
    (``StripJointPrefixTransport.source_witness,
      [``StripPartialColouring.validExcept_of_source,
       ``StripPuncturedExtension.terminal_iff]),
    (``StripJointPrefixTransport.joint_history,
      [``StripJointPrefixTransport.project_history,
       ``StripJointPrefixTransport.source_witness]),
    (``StripJointPrefixTransport.joint_switch,
      [``StripJointPrefixTransport.joint_history]),
    (``StripJointPrefixExample.sourceReading,
      [``StripSixPhaseExample.sourceHom, ``StripJointPrefixExample.source_retained]),
    (``StripJointPrefixExample.switch_keeps_prefix,
      [``StripJointPrefixTransport.joint_switch, ``StripJointPrefixExample.sourceReading,
       ``StripJointPrefixExample.exteriorReading, ``StripJointPrefixExample.aligned])]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.Bulk,
    `FourColor.fourColorTheorem, `FourColor.CompositionalComplete,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `FourColor.ResidualSeedRepairData, `FourColor.DiamondProfileData,
    `FourColor.StripSixJointRepair]
  let mut all : NameSet := {}
  for (root, required) in contracts do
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
    for name in required do
      unless seen.contains name do
        throwError m!"Missing semantic dependency in {root}: {name}"
    for name in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains name do
        throwError m!"Unexpected axiom in {root}: {name}"
    logInfo m!"Audited {root}"
  logInfo m!"Joint-prefix transport: {contracts.length} roots; {all.toList.length} declarations."

end FourColor.StripJointPrefixAudit
