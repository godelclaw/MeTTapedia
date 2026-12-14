import MettapediaFourColor.PairedCapacity
import MettapediaFourColor.CylinderHeawood
import MettapediaFourColor.PairedCut
import Lean.Util.CollectAxioms

/-! Audit the general transport, the conditional cut criterion and
the constructive cylinder separately. -/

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
    (``PairedOrientation.criterion, [``PairedOrientation.sufficient,
      ``PairedOrientation.necessary]),
    (``PairedOrientation.quota, [``PairedOrientation.sufficient,
      ``PairedOrientation.necessary]),
    (``SphericalTurns.integrate, [``SphericalTurns.exactness]),
    (``HeawoodAssembly.assemble, [``SphericalPatchAssembly.assembly_iff,
      ``SphericalTurns.integrate,
      ``HeawoodAssembly.seam]),
    (``PairedCut.finish, [``PairedSigns.supply,
      ``PairedOrientation.quota,
      ``HeawoodAssembly.assemble]),
    (``PairedCapacity.realizable_iff, [``PairedSigns.supply,
      ``PairedOrientation.quota, ``PairedSigns.at_place]),
    (``PairedCapacity.one_band, [``PairedCapacity.bound,
      ``PairedCapacity.total, ``CylinderDarts.dart_count]),
    (``PairedCut.projection, [``PairedSigns.place]),
    (``PairedCut.obstruction, []),
    (``CylinderSignSeed.shift, [``CylinderSignSeed.advance]),
    (``CylinderHeawood.seam, [``CylinderDarts.flip,
      ``CylinderSignSeed.advance]),
    (``CylinderHeawood.supplied, [``CylinderSignSeed.start,
      ``CylinderSignSeed.prepend,
      ``CylinderSignSeed.cancel,
      ``CylinderHeawood.signing,
      ``HeawoodAssembly.assemble,
      ``CylinderDarts.geometry,
      ``CylinderDarts.simple])]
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
  logInfo m!"Paired triangles: {roots.length} roots, \
    {all.toList.length} declarations, standard axioms only."
