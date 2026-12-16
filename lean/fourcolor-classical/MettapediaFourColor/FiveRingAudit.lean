import MettapediaFourColor.FiveRingNative
import MettapediaFourColor.FiveRingChain
import MettapediaFourColor.FiveRingComposition
import MettapediaFourColor.FiveRingRoutingCodes
import Lean.Util.CollectAxioms

/-! Audit the two boundary laws, graph substitution and Boolean presentations. -/
open Lean Elab Command
open FourColor FiveRingReturn FiveRingCodes

private def originalCertificate : Name → Bool
  | .str stem "reducible" =>
    stem.toString.startsWith "FourColor.Bulk.Cfg" || stem.toString.startsWith "FourColor.Bulk.Hyb"
  | _ => false

run_cmd do
  let env ← getEnv
  let roots := [
    ``Loop.arbitrary, ``Loop.sharp, ``Ports.insert_rows,
    ``inflate, ``smaller_geometry, ``dart_saving, ``strict_drop, ``native_lift,
    ``incoming_unique, ``forced, ``relay, ``eliminate, ``tight, ``advance,
    ``boundary, ``unique_chain, ``end_ring, ``cylinder_rigid, ``seven_drift,
    ``unique_key, ``conserved, ``normal, ``orders_complete, ``local_move, ``six,
    ``routing, ``six_to, ``transport, ``classify, ``row_chain, ``threshold,
    ``Ports.readback, ``Ports.interface, ``Ports.replace, ``Ports.lift, ``Ports.descent,
    ``three_needed, ``match_key, ``Ports.join_pieces, ``numbering, ``exact_encoding,
    ``clash_iff, ``drift_iff, ``fork_iff, ``frame_iff, ``build_iff, ``complete_contacts,
    ``anchor_iff, ``loss_iff, ``refute_clash, ``refute_drift, ``refute_fork, ``refute_frame,
    ``refute_build, ``refute_change, ``flag_bounds, ``closed_moves, ``refute_routing]
  let forbidden := [`sorryAx, `Lean.ofReduceBool,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.TriangleChainComplete,
    `FourColor.Present, `FourColor.Reduce, `FourColor.Configurations,
    `FourColor.theConfigs, `FourColor.theRedpart, `FourColor.Discharge,
    `FourColor.theDrules, `FourColor.baseDrules, `FourColor.redpartSound_theRedpart,
    `FourColor.P2Replay62, `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `FourColor.Hypermap.MinimalCounterExample,
    `FourColor.GraphBackedVertexMinimalTaitCounterexample,
    `FourColor.checkCert_sound, `FourColor.check_reducible_valid,
    `FourColor.reducibility, `FourColor.reducible_all]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mustUse := [
    (``native_lift, [``inflate,``Loop.from_one,``Loop.arbitrary,``HingeFive.shift,
      ``NativeBandSource.originalHom]),
    (``Ports.insert_rows, [``Ports.readback,``Loop.arbitrary,``Run.append]),
    (``Loop.sharp, [``force_side,``back_side]),
    (``strict_drop, [``dart_saving,``NativeBandSource.actual_source_darts]),
    (``cylinder_rigid, [``unique_chain,``relay,``forced,``FiveCylinderPalette.fits]),
    (``threshold, [``transport,``row_chain]),
    (``Ports.lift, [``Ports.readback,``classify,``conserved,``six,``move_sound,``normal]),
    (``Ports.join_pieces, [``match_key,``Ports.interface,``six,``conserved]),
    (``three_needed, [``transport,``unique_key]),
    (``refute_change, [``exact_encoding,``conserved]),
    (``refute_routing, [``closed_moves,``six])]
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
  logInfo m!"Pentagonal boundary transport: {roots.length} roots, \
    {all.toList.length} declarations, standard axioms only."
