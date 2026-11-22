import MettapediaFourColor.SingleSixAdjacentFanNormalization
import Lean.Util.CollectAxioms

/-! Audit of actual adjacent-tip supply and complete shared reconstruction. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let geometric := [``FourColor.SingleSixRimStars.neighbours_five,
    ``FourColor.SingleSixOuterCircuit.injective,
    ``FourColor.SingleSixOuterDisk.cap,
    ``FourColor.SingleSixOuterDisk.boundary_adj,
    ``FourColor.SingleSixEvenWheelGeometry.rimSlot_injective,
    ``FourColor.SingleSixEvenWheelGeometry.rimSlot_covers,
    ``FourColor.SingleSixEvenWheelGeometry.rimSlot_row,
    ``FourColor.SingleSixEvenWheelGeometry.hats_independent,
    ``FourColor.SingleSixEvenWheelGeometry.cluster_connected,
    ``FourColor.SingleSixEvenWheelGeometry.strict_darts,
    ``FourColor.AdjacentTipFanOccurrence.Data.connected,
    ``FourColor.AdjacentTipFanOccurrence.Data.strict_darts,
    ``FourColor.SingleSixAdjacentFanSupply.occurrence,
    ``FourColor.SingleSixAdjacentFanConnected.connected,
    ``FourColor.SingleSixAdjacentFanNormalization.planar_and_faithful,
    ``FourColor.SingleSixAdjacentFanNormalization.geometry,
    ``FourColor.SingleSixAdjacentFanNormalization.strict_darts]
  let roots := geometric ++ [``FourColor.AdjacentTipFanReconstruction.reconstruct,
    ``FourColor.SingleSixAdjacentFanSupply.reconstruct,
    ``FourColor.SingleSixAdjacentFanNormalization.supplied,
    ``FourColor.SingleSixAdjacentFanNormalization.reconstruct]
  let forbidden := [`sorryAx, `Lean.ofReduceBool,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.TriangleChainComplete,
    `FourColor.Bulk, `FourColor.Present, `FourColor.Reduce,
    `FourColor.Configurations, `FourColor.theConfig, `FourColor.theRedpart,
    `FourColor.Discharge, `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `FourColor.P2Replay62, `FourColor.Hypermap.MinimalCounterExample,
    `FourColor.GraphBackedVertexMinimalTaitCounterexample,
    `FourColor.checkCert_sound, `FourColor.check_reducible_valid,
    `FourColor.reducibility, `FourColor.reducible_all,
    `FourColor.NativeTwoSeamContinuation.Smaller,
    `FourColor.NativeSourceReturnFrontier.SourceSmaller,
    `FourColor.SingleSixOuterDisk.independent_hats,
    `FourColor.SixTipFanRecognition, `FourColor.SixTipFanModel,
    `FourColor.SixTipFanNative, `FourColor.SixTipFanContinuation,
    `FourColor.FiveRimTwelveWheel, `FourColor.FiveRimTwelveContinuation]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut all : NameSet := {}
  for root in roots do
    unless env.contains root do throwError m!"Missing adjacent-tip root: {root}"
    let mut todo := [root]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let name := todo.head!
      todo := todo.tail!
      if !seen.contains name then
        seen := seen.insert name
        all := all.insert name
        if forbidden.any (·.isPrefixOf name) then
          throwError m!"Forbidden adjacent-tip dependency in {root}: {name}"
        if geometric.contains root && name == ``FourColor.FanDominoRepair.reconstruct then
          throwError m!"Colouring repair hidden in geometric supply: {root}"
        if let some declaration := env.find? name then
          todo := declaration.getUsedConstantsAsSet.toList ++ todo
    if root == ``FourColor.SingleSixAdjacentFanSupply.reconstruct then
      for required in [``FourColor.SingleSixAdjacentFanSupply.occurrence,
          ``FourColor.SingleSixEvenWheelGeometry.hats_independent,
          ``FourColor.SingleSixOuterDisk.boundary_adj,
          ``FourColor.SingleDefectDiskChords.boundary_adj_at,
          ``FourColor.AdjacentTipFanReconstruction.reconstruct,
          ``FourColor.FanDominoRepair.reconstruct] do
        unless seen.contains required do
          throwError m!"Missing actual supply or joint reconstruction: {required}"
    if root == ``FourColor.SingleSixAdjacentFanNormalization.supplied then
      for required in [``FourColor.SingleSixAdjacentFanSupply.occurrence,
          ``FourColor.SingleSixAdjacentFanConnected.connected,
          ``FourColor.SingleClusterFacialNormalization.supplied,
          ``FourColor.SingleClusterCarrier.planar_and_faithful,
          ``FourColor.AdjacentTipFanReconstruction.reconstruct] do
        unless seen.contains required do
          throwError m!"Missing supplied planar normalization: {required}"
    if root == ``FourColor.SingleSixAdjacentFanNormalization.reconstruct then
      for required in [``FourColor.NativeDigonNormalization.reconstruct,
          ``FourColor.SingleSixAdjacentFanNormalization.planar_and_faithful,
          ``FourColor.SingleSixAdjacentFanSupply.reconstruct] do
        unless seen.contains required do
          throwError m!"Missing complete native reconstruction: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected adjacent-tip axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Adjacent retained tips: {roots.length} roots, {all.toList.length} declarations. \
    Standard axioms only. Actual even single-six spheres supply the complete \
    open-fan occurrence, independent hats, connected cluster and complement, \
    faithful planar carrier, actual spherical triangular normalization, \
    strict source darts and full reconstruction from one joint quotient \
    colouring. No recursive colouring or classical proof is assumed. \
    Degree/parity admission and full five/six induction remain open."

#check FourColor.SingleSixOuterDisk.boundary_adj
#check FourColor.SingleSixAdjacentFanSupply.occurrence
#check FourColor.SingleSixAdjacentFanSupply.reconstruct
#check FourColor.SingleSixAdjacentFanNormalization.supplied
#check FourColor.SingleSixAdjacentFanNormalization.reconstruct
