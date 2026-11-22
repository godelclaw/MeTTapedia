import MettapediaFourColor.NativeFiveEarRetainedHatContinuation
import Lean.Util.CollectAxioms

/-! Dependency audit of actual eleven-fan admission and its five-ear consumer. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let geometry := [``FourColor.SingleClusterFacialNormalization.supplied,
    ``FourColor.SingleClusterFacialNormalization.digon_middle,
    ``FourColor.SingleClusterFacialNormalization.digons_positive,
    ``FourColor.SingleClusterFacialNormalization.degree_balance,
    ``FourColor.ClosedFanRetainedHatTriangles.exterior_triangle,
    ``FourColor.ClosedFanRetainedHatDigons.outside_digon,
    ``FourColor.ClosedFanRetainedHatDigons.no_digons,
    ``FourColor.ClosedElevenFanPentagons.original_count,
    ``FourColor.ClosedElevenFanPentagons.remaining_bound,
    ``FourColor.ClosedElevenFanDegreeBounds.outside_label,
    ``FourColor.ClosedElevenFanDegreeBounds.balance,
    ``FourColor.ClosedElevenFanDegreeBounds.upper,
    ``FourColor.ClosedElevenFanDegreeBounds.remote,
    ``FourColor.ClosedElevenFanOddBudget.old_or_free,
    ``FourColor.ClosedElevenFanOddBudget.budget,
    ``FourColor.ClosedElevenFanLowVertex.tip_digons,
    ``FourColor.ClosedElevenFanLowVertex.low_neighbour,
    ``FourColor.ClosedElevenFanNormalization.geometry,
    ``FourColor.ClosedElevenFanNormalization.strict_darts]
  let independent := geometry ++ [``FourColor.ClosedElevenFanNormalization.supplied,
    ``FourColor.ClosedElevenFanNormalization.reconstruct]
  let continuation := [``FourColor.ClosedElevenFanContinuation.normalized_colour,
    ``FourColor.ClosedElevenFanContinuation.colourable,
    ``FourColor.NativeFiveEarRetainedHatContinuation.all_five,
    ``FourColor.NativeFiveEarRetainedHatContinuation.colourable_or_six]
  let roots := independent ++ continuation
  let forbidden := [`sorryAx, `Lean.ofReduceBool,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.TriangleChainComplete,
    `FourColor.Bulk, `FourColor.Present, `FourColor.Reduce,
    `FourColor.theConfig, `FourColor.theRedpart, `FourColor.Discharge,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `FourColor.P2Replay62, `FourColor.Hypermap.MinimalCounterExample,
    `FourColor.GraphBackedVertexMinimalTaitCounterexample,
    `FourColor.checkCert_sound, `FourColor.check_reducible_valid,
    `FourColor.reducibility, `FourColor.reducible_all,
    `FourColor.NativeSourceReturnFrontier.SourceSmaller,
    `FourColor.NativeSixOdd.Smaller, `FourColor.NativeSevenOdd.Smaller]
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
          throwError m!"Forbidden dependency in {root}: {name}"
        if independent.contains root &&
            (``FourColor.NativeTwoSeamContinuation.Smaller).isPrefixOf name then
          throwError m!"Independent admission geometry uses a recursive colouring: {name}"
        if geometry.contains root &&
            [``FourColor.ClosedFanRetainedHatRepair.repair,
              ``FourColor.ClosedFanRetainedHatRepair.reset,
              ``FourColor.ClosedFanRetainedHatPath.reconstruct].contains name then
          throwError m!"Degree geometry depends on a colouring repair: {name}"
        if let some declaration := env.find? name then
          todo := declaration.getUsedConstantsAsSet.toList ++ todo
    if root == ``FourColor.NativeFiveEarRetainedHatContinuation.all_five then
      for required in [``FourColor.ClosedElevenFanModel.iso,
          ``FourColor.ClosedElevenFanNative.connected,
          ``FourColor.ClosedElevenFanNormalization.strict_darts,
          ``FourColor.ClosedElevenFanOddBudget.budget,
          ``FourColor.ClosedElevenFanLowVertex.low_neighbour,
          ``FourColor.ClosedElevenFanNormalization.reconstruct,
          ``FourColor.NativeBoundedNormalization.normalize,
          ``FourColor.NativeTwoSeamContinuation.Smaller,
          ``FourColor.NativeEarBatch.Form.reconstruct,
          ``FourColor.ClosedFanRetainedHatRepair.repair,
          ``Mettapedia.GraphTheory.FourColor.KempeChainCertificate.Step.switch] do
        unless seen.contains required do
          throwError m!"Missing actual admission or complete reconstruction: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Eleven-fan admission: {roots.length} roots, {all.toList.length} declarations. \
    Standard axioms only. Geometric degree bounds and the twelve-odd budget \
    are independent of recursive colourings. The actual five-ear consumer \
    uses only the explicit strict native induction hypothesis, retains \
    complete compatible witnesses and strictly decreases actual darts. \
    The exceptional-six branch, full induction closure, independent small \
    original bases and universal five/six colouring remain open."

#check FourColor.ClosedElevenFanContinuation.colourable
#check FourColor.NativeFiveEarRetainedHatContinuation.all_five
#check FourColor.NativeFiveEarRetainedHatContinuation.colourable_or_six
