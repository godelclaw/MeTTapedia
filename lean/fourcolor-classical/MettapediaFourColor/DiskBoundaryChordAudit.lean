import MettapediaFourColor.PuncturedStarGeometry
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.DiskBoundaryChordExclusion.boundary_edges,
    ``FourColor.DiskBoundaryChordExclusion.boundary_adj,
    ``FourColor.DiskBoundaryChordExclusion.boundaryEmbedding,
    ``FourColor.InducedDiskRecognition.Reading.geometry,
    ``FourColor.InducedDiskRecognition.Reading.cap,
    ``FourColor.PuncturedStarReturns.advance,
    ``FourColor.PuncturedStarReturns.returns,
    ``FourColor.PuncturedStarGeometry.kept_degree,
    ``FourColor.PuncturedStarGeometry.cap,
    ``FourColor.PuncturedStarGeometry.rim_adj,
    ``FourColor.PuncturedStarGeometry.supplied]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.Bulk, `FourColor.Present,
    `FourColor.Configurations, `FourColor.theConfig, `FourColor.theRedpart,
    `FourColor.Discharge, `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.TriangleChainComplete,
    `FourColor.P2Replay62, `FourColor.WheelComplete, `FourColor.DiamondProfileData,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `FourColor.check_reducible_valid, `FourColor.Hypermap.MinimalCounterExample,
    `FourColor.MinimalExceptionalEmbedding, `FourColor.ReferenceEvenWheelExclusion]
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
    if root == ``FourColor.PuncturedStarGeometry.rim_adj ||
        root == ``FourColor.PuncturedStarGeometry.supplied then
      for required in [``FourColor.DiskBoundaryChordExclusion.boundary_edges,
        ``FourColor.InducedDiskRecognition.Reading.cap,
        ``FourColor.InducedDiskRecognition.Reading.connected,
        ``FourColor.InducedSphericalRotation.euler,
        ``FourColor.PuncturedStarReturns.advance,
        ``FourColor.PuncturedStarReturns.returns,
        ``FourColor.PuncturedStarGeometry.kept_degree] do
        unless seen.contains required do
          throwError m!"Missing actual punctured-star geometry: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Disk boundary chord exclusion: {roots.length} roots; \
    {all.toList.length} declarations. Standard axioms only. The actual \
    punctured spherical star supplies the disk and induced rim. \
    Outer-annulus supply and recursive colouring remain separate."
