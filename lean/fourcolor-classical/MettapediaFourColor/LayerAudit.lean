import MettapediaFourColor.LayerBoundary
import MettapediaFourColor.LayerShared
import MettapediaFourColor.LayerEars
import MettapediaFourColor.LayerPeriodic
import MettapediaFourColor.LayerRoutes
import MettapediaFourColor.LayerContact
import Lean.Util.CollectAxioms

/-! Audit the distance test and its geometric consumers independently of the catalogue. -/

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
    `FourColor.Hypermap.MinimalCounterExample,
    `FourColor.GraphBackedVertexMinimalTaitCounterexample,
    `FourColor.checkCert_sound, `FourColor.check_reducible_valid,
    `FourColor.reducibility, `FourColor.reducible_all]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mustUse : List (Name × List Name) := [
    (``LayerParity.criterion, [``LayerParity.complete, ``LayerParity.forward,
      ``LayerParity.balanced_iff]),
    (``Layer.sphere, [``LayerParity.criterion, ``Layer.balanced_parts]),
    (``Layer.colouring, []),
    (``Layer.phases, [``Layer.factors]),
    (``Layer.test, [``Layer.sphere]),
    (``Layer.unrestricted, [``Layer.binary, ``Layer.test]),
    (``Layer.turn19_joint, [``Layer.Profile.sound, ``Layer.joint, ``Layer.separate_layers,
      ``Layer.Examples.turn19_checked]),
    (``Layer.invariant, [``Layer.Levels.transport, ``Layer.test]),
    (``Layer.Levels.unique, [``Layer.Levels.attained, ``Layer.Levels.bound]),
    (``Layer.contact, [``Layer.Pivot.move, ``Layer.Levels.unique, ``Layer.paired]),
    (``Layer.Profile.sound, [``Layer.Profile.follow, ``Layer.paired]),
    (``Layer.saved, [``Layer.Profile.reconstruct, ``Layer.Profile.sound, ``Layer.test,
      ``Layer.colouring]),
    (``Layer.parent, [``HingeCylinder.expand, ``Layer.Examples.oneEar_checked]),
    (``Layer.refined, [``MidpointSubdivision.strictDarts, ``MidpointSubdivision.reconstruct,
      ``Layer.Examples.refine42_checked]),
    (``Layer.Tower.reconstruct, [``MidpointSubdivision.reconstruct, ``Layer.test]),
    (``Layer.Cylinder.zero, []),
    (``Layer.detects_iff, [``RotationMatch.exact_root, ``RotationMatch.found]),
    (``Layer.profile_match, [``Layer.matching, ``Layer.invariant, ``Layer.Profile.sound]),
    (``Layer.Cylinder.all_widths, [``Layer.Cylinder.family, ``Layer.Cylinder.odd_family,
      ``Layer.Cylinder.distances, ``Layer.matching, ``RotationMatch.reflected]),
    (``Layer.Cylinder.window, [``Layer.Cylinder.spread, ``Layer.test]),
    (``Layer.Cylinder.separation, [``Layer.Cylinder.no_midpoints, ``Layer.Cylinder.window,
      ``Layer.Cylinder.obstruction, ``Layer.Cylinder.odd_family]),
    (``Layer.Cylinder.family, [``Layer.Cylinder.alternating, ``Layer.Cylinder.fromPole,
      ``SimpleSphericalBacking.sphere]),
    (``Layer.Ears.closed, [``Layer.Ears.transport, ``Layer.Ears.levels,
      ``SelectedFaceInsertions.sphere, ``HingeCylinder.ear_descent]),
    (``Layer.Ears.reversed, [``Layer.Ears.blocked]),
    (``Layer.steps, [``Layer.queries]),
    (``Layer.exact_route, [``Layer.semantics]),
    (``Layer.exact_observer, [``Layer.observer]),
    (``Layer.joint, [``Layer.phases, ``Layer.exact_route, ``Layer.read]),
    (``Layer.diagonal, [``TriangleHinge.switch_iff, ``Layer.read])]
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
  logInfo m!"Distance layers: {roots.length} roots, \
    {all.toList.length} declarations, standard axioms only."
