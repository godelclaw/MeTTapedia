import MettapediaFourColor.FiveRimTwelveWheel
import MettapediaFourColor.NativeTightTwelveOccurrence
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.FiveRimAnnulus.cells,
    ``FourColor.FiveRimAnnulus.boundary_injective,
    ``FourColor.FiveRimAnnulus.neighbours,
    ``FourColor.FiveRimOuterReturns.lost_neighbours,
    ``FourColor.FiveRimOuterReturns.advance,
    ``FourColor.FiveRimOuterReturns.returns,
    ``FourColor.FiveRimOuterGeometry.cap,
    ``FourColor.FiveRimOuterGeometry.boundary_adj,
    ``FourColor.FiveRimTwelveWheel.occurrence,
    ``FourColor.FiveRimTwelveWheel.free_card,
    ``FourColor.FiveRimTwelveWheel.shared_free,
    ``FourColor.FiveRimTwelveWheel.strict_retained_darts,
    ``FourColor.FiveRimTwelveWheel.reconstruct,
    ``FourColor.NativeTightTwelveOccurrence.supplied]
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
    if root == ``FourColor.FiveRimTwelveWheel.occurrence then
      for required in [``FourColor.FiveRimAnnulus.boundary_injective,
        ``FourColor.FiveRimOuterGeometry.boundary_adj,
        ``FourColor.InducedDiskRecognition.Reading.cap,
        ``FourColor.FiveRimOuterReturns.advance,
        ``FourColor.FiveRimOuterReturns.returns,
        ``FourColor.DiskBoundaryChordExclusion.boundary_edges] do
        unless seen.contains required do
          throwError m!"Missing supplied annular geometry: {required}"
    if root == ``FourColor.FiveRimTwelveWheel.reconstruct then
      for required in [``FourColor.FiveRimTwelveWheel.occurrence,
        ``FourColor.JointWheelReconstruction.reconstruct,
        ``FourColor.JointWheelReconstruction.reconstruct_unchanged] do
        unless seen.contains required do
          throwError m!"Missing complete joint witness reconstruction: {required}"
    if root == ``FourColor.NativeTightTwelveOccurrence.supplied then
      for required in [``FourColor.FiveRimTwelveWheel.occurrence,
        ``FourColor.FiveRimTwelveWheel.reconstruct,
        ``FourColor.FiveRimTwelveWheel.strict_retained_darts,
        ``FourColor.NativeTightEarBatch.supplied,
        ``FourColor.NativeEarBatch.strict,
        ``FourColor.NativeSimpleEarBatch.tight,
        ``FourColor.NativeSimpleRealization.sphere] do
        unless seen.contains required do
          throwError m!"Missing actual native ear/wheel consumer: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"All-five annulus: {roots.length} roots; {all.toList.length} declarations. \
    Standard axioms only. Actual disk geometry supplies a matched twelve-wheel, \
    its shared free attachments, complete reconstruction and retained-dart descent. \
    The actual tight six-ear consumer reconstructs the native source. \
    Native normalization, admitted recursive outputs and full induction remain separate."
