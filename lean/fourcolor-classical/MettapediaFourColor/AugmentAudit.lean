import MettapediaFourColor.AugmentReference
import MettapediaFourColor.AugmentStrand
import MettapediaFourColor.AugmentFence
import MettapediaFourColor.AugmentPrefix
import MettapediaFourColor.AugmentRelay
import Lean.Util.CollectAxioms

/-! Audit the matching repairs and the conditional endpoint independently of the catalogue. -/

open Lean Elab Command
open FourColor

private def originalCertificate : Name → Bool
  | .str stem "reducible" =>
    stem.toString.startsWith "FourColor.Bulk.Cfg" || stem.toString.startsWith "FourColor.Bulk.Hyb"
  | _ => false

run_cmd do
  let env ← getEnv
  let forbidden := [`sorryAx, `Lean.ofReduceBool,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.TriangleChainComplete,
    `FourColor.Present, `FourColor.Reduce, `FourColor.Configurations,
    `FourColor.theConfigs, `FourColor.theRedpart, `FourColor.Discharge,
    `FourColor.theDrules, `FourColor.baseDrules, `FourColor.redpartSound_theRedpart,
    `FourColor.P2Replay62, `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `FourColor.checkCert_sound, `FourColor.check_reducible_valid,
    `FourColor.reducibility, `FourColor.reducible_all]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mustUse : List (Name × List Name) := [
    (``Augment.start, []),
    (``Augment.terminal, []),
    (``Augment.exact_repair, [``Layer.joint]),
    (``Augment.Batch.move, []),
    (``Augment.Batch.repair, []),
    (``Augment.Batch.strict, []),
    (``Augment.Batch.joint, [``Augment.Batch.strict]),
    (``Augment.failed_iff, []),
    (``Augment.off_cut, []),
    (``Augment.Crossing.paired, []),
    (``Augment.Crossing.advance, [``Augment.Crossing.lift, ``Augment.Crossing.gain]),
    (``Augment.Star.fresh, []),
    (``Augment.Star.reduce, [``Augment.Star.state, ``Augment.Star.rank_le]),
    (``Augment.supply, [``Augment.Star.reduce]),
    (``Augment.short_supply, [``Augment.supply]),
    (``Augment.density, []),
    (``Augment.above_threshold, []),
    (``Augment.exact_budget, [``Augment.necessary, ``Augment.sufficient]),
    (``Augment.signs_improve, []),
    (``Augment.shortage_iff, []),
    (``Augment.Shortage.load, []),
    (``Augment.supply_iff, [``Augment.shortage_iff, ``Augment.Shortage.load]),
    (``Augment.Frontier.long_edge, []),
    (``Augment.Frontier.bound, [``Augment.density]),
    (``Augment.classify, [``Augment.supply, ``Augment.Crossing.advance]),
    (``Augment.finish, [``Augment.classify, ``Augment.terminal,
      ``Augment.supply_iff, ``Augment.Frontier.bound]),
    (``Augment.from_cut, [``Augment.start, ``Augment.finish]),
    (``Augment.no_minimal, [``Augment.from_cut]),
    (``Augment.fourColor_of_remaining, [``Augment.no_minimal,
      ``FourColor.fourColorTheorem_of_unavoidability]),
    (``Augment.drawing_of_remaining, [``Augment.fourColor_of_remaining]),
    (``Augment.Wire.local_iff, []),
    (``Augment.Wire.exact_run, []),
    (``Augment.Wire.fill, []),
    (``Augment.Wire.necessary, []),
    (``Augment.Wire.unbounded, []),
    (``Augment.Wire.forced_changes, []),
    (``Augment.Wire.outer_changes, []),
    (``Augment.Wire.one_each, []),
    (``Augment.Wire.beyond_cut, []),
    (``Augment.Prefix.impossible, []),
    (``Augment.Prefix.beyond, [``Augment.Prefix.impossible]),
    (``Augment.Fence.disturbed, []),
    (``Augment.Fence.many, [``Augment.Fence.disturbed]),
    (``Augment.Relay.read, []),
    (``Augment.Relay.cross, []),
    (``Augment.Relay.reconstruct, []),
    (``Augment.Relay.advance, []),
    (``Augment.Relay.close, [])]
  let roots := mustUse.map Prod.fst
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
        unless [``Augment.no_minimal, ``Augment.fourColor_of_remaining,
            ``Augment.drawing_of_remaining].contains root do
          if [`FourColor.Hypermap.MinimalCounterExample,
              `FourColor.GraphBackedVertexMinimalTaitCounterexample].any (·.isPrefixOf name) then
            throwError m!"Minimality used in {root}: {name}"
        if originalCertificate name || forbidden.any (·.isPrefixOf name) then
          throwError m!"Forbidden dependency in {root}: {name}"
        if let some declaration := env.find? name then
          todo := declaration.getUsedConstantsAsSet.toList ++ todo
    for (consumer,dependencies) in mustUse do
      if consumer == root then
        for dependency in dependencies do
          unless seen.contains dependency do
            throwError m!"Missing required dependency in {root}: {dependency}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
  logInfo m!"Matching repairs: {roots.length} roots, \
    {all.toList.length} declarations, standard axioms only."
