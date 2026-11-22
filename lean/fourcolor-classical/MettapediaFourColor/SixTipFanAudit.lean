import MettapediaFourColor.OriginalFanSaturatedFrontier
import Lean.Util.CollectAxioms

/-! Audit of geometric six-tip fan supply, admission and original-source consumption. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.SingleOutsideNeighbourDegree.triangle_iff,
    ``FourColor.SingleOutsideNeighbourDegree.triangle_count,
    ``FourColor.SingleOutsideNeighbourDegree.degree_two,
    ``FourColor.ClosedFanAllHatTriangles.exterior_triangle,
    ``FourColor.ClosedFanAllHatDigons.no_digons,
    ``FourColor.SixTipFanRecognition.injective,
    ``FourColor.SixTipFanRecognition.independent,
    ``FourColor.SixTipFanRecognition.tip_star,
    ``FourColor.SixTipFanModel.iso,
    ``FourColor.SixTipFanConnected.connected,
    ``FourColor.SixTipFanNative.connected,
    ``FourColor.SixTipFanNative.smaller_geometry,
    ``FourColor.SixTipFanNative.reconstruct,
    ``FourColor.SixTipFanNormalization.supplied,
    ``FourColor.SixTipFanNormalization.strict_darts,
    ``FourColor.SixTipFanNormalization.reconstruct,
    ``FourColor.SixTipFanPentagons.remaining_bound,
    ``FourColor.SixTipFanDegreeBounds.upper,
    ``FourColor.SixTipFanDegreeBounds.remote,
    ``FourColor.SixTipFanTipDegree.two,
    ``FourColor.SixTipFanTipDegree.low_neighbour,
    ``FourColor.SixTipFanOddBudget.budget,
    ``FourColor.SixTipFanContinuation.colourable,
    ``FourColor.WheelRimShift.rim,
    ``FourColor.NativeFiveEarFanContinuation.colourable,
    ``FourColor.NativeFanSaturatedFrontier.supplied,
    ``FourColor.NativeFanSaturatedFrontier.remaining_cases,
    ``FourColor.OriginalFanSaturatedFrontier.supplied]
  let conditional := [``FourColor.SixTipFanContinuation.colourable,
    ``FourColor.NativeFiveEarFanContinuation.colourable,
    ``FourColor.NativeFanSaturatedFrontier.supplied,
    ``FourColor.OriginalFanSaturatedFrontier.supplied]
  let recursive := [`FourColor.NativeTwoSeamContinuation.Smaller,
    `FourColor.NativeSourceReturnFrontier.SourceSmaller]
  let forbidden := [`sorryAx, `Lean.ofReduceBool,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.TriangleChainComplete,
    `FourColor.Bulk, `FourColor.Present, `FourColor.Reduce,
    `FourColor.Configurations, `FourColor.theConfig, `FourColor.theRedpart,
    `FourColor.Discharge, `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `FourColor.P2Replay62, `FourColor.Hypermap.MinimalCounterExample,
    `FourColor.GraphBackedVertexMinimalTaitCounterexample,
    `FourColor.checkCert_sound, `FourColor.check_reducible_valid,
    `FourColor.reducibility, `FourColor.reducible_all]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut all : NameSet := {}
  for root in roots do
    unless env.contains root do throwError m!"Missing theorem: {root}"
    let mut todo := [root]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let name := todo.head!
      todo := todo.tail!
      if !seen.contains name then
        seen := seen.insert name
        all := all.insert name
        if forbidden.any (·.isPrefixOf name) then
          throwError m!"Forbidden fan dependency in {root}: {name}"
        if !conditional.contains root && recursive.any (·.isPrefixOf name) then
          throwError m!"Unexpected recursive colouring hypothesis in {root}: {name}"
        if let some declaration := env.find? name then
          todo := declaration.getUsedConstantsAsSet.toList ++ todo
    if root == ``FourColor.NativeFiveEarFanContinuation.colourable then
      for required in [``FourColor.SixTipFanContinuation.colourable,
          ``FourColor.SixTipFanNative.reconstruct,
          ``FourColor.SixTipFanModel.iso,
          ``FourColor.SingleSixOuterDisk.independent_hats,
          ``FourColor.SixTipFanConnected.connected,
          ``FourColor.SingleOutsideNeighbourDegree.degree_two,
          ``FourColor.SixTipFanOddBudget.budget,
          ``FourColor.NativeBoundedNormalization.normalize,
          ``FourColor.NativeEarBatch.strict,
          ``FourColor.NativeFiveEarFanLink.supplied,
          ``FourColor.WheelRimShift.rim,
          ``FourColor.ClosedElevenFanContinuation.colourable,
          ``FourColor.NativeTwoSeamContinuation.Smaller] do
        unless seen.contains required do
          throwError m!"Missing actual fan admission or reconstruction: {required}"
      if seen.contains ``FourColor.NativeSourceReturnFrontier.SourceSmaller then
        throwError "Five-ear repair unexpectedly uses the source induction hypothesis"
    if root == ``FourColor.OriginalFanSaturatedFrontier.supplied then
      for required in [``FourColor.OriginalWheelSimpleEntry.supplied,
          ``FourColor.NativeFiveEarFanContinuation.colourable,
          ``FourColor.NativeFanSaturatedFrontier.supplied,
          ``FourColor.OriginalWheelNativeDomain.reconstruct] do
        unless seen.contains required do
          throwError m!"Missing actual original-source consumer: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Six-tip fan continuation: {roots.length} roots, {all.toList.length} declarations. \
    Standard axioms only. Geometry supplies the whole fan, connected complement, \
    planar strict carrier, joint complete repair, native tip degree two and \
    twelve-odd admission. The actual five-ear parent reconstructs, and original \
    sources consume that branch. Native/source induction hypotheses remain \
    explicit; independent small sources and universal closure remain open. \
    No completed Four Colour theorem, original certificate or discharging is used."

#check FourColor.NativeFiveEarFanContinuation.colourable
#check FourColor.OriginalFanSaturatedFrontier.supplied
