import MettapediaFourColor.NativeSingleEarIndependentReturn
import MettapediaFourColor.NativeEarIndependentSourceReturn
import Lean.Util.CollectAxioms

/-! Audit of geometric seam exclusion and independent native source returns. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.NativeFiveSixSeamReduction.vertex_minimum,
    ``FourColor.NativeFiveSixSeamReduction.nonbase,
    ``FourColor.NativeFiveSixSeamReduction.two_loss,
    ``FourColor.NativeFiveSixSeamReduction.two_edge,
    ``FourColor.NativeFiveSixSeamReduction.two_profile,
    ``FourColor.NativeFiveSixSeamReduction.two_other_profile,
    ``FourColor.NativeFiveSixSeamReduction.two_small,
    ``FourColor.NativeFiveSixSeamReduction.two_neighbours,
    ``FourColor.NativeFiveSixSeamThree.supplied,
    ``FourColor.NativeFiveSixSeamSupply.exclude,
    ``FourColor.NativeFiveSixSeamSupply.degree_sum,
    ``FourColor.NativeFiveSixSimple.seam_sum,
    ``FourColor.NativeFiveSixSimple.simple,
    ``FourColor.NativeSingleEarIndependentReturn.supplied,
    ``FourColor.NativeSingleEarIndependentReturn.closed,
    ``FourColor.NativeEarIndependentSourceReturn.supplied,
    ``FourColor.NativeEarIndependentSourceReturn.closed,
    ``FourColor.NativeEarIndependentSourceReturn.three_ears_nine_odd,
    ``FourColor.NativeEarIndependentSourceReturn.two_ears_nine_or_ten_odd]
  let sourceConsumers := [``FourColor.NativeSingleEarIndependentReturn.closed,
    ``FourColor.NativeEarIndependentSourceReturn.closed,
    ``FourColor.NativeEarIndependentSourceReturn.three_ears_nine_odd,
    ``FourColor.NativeEarIndependentSourceReturn.two_ears_nine_or_ten_odd]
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
    `FourColor.ReferenceEvenWheelExclusion, `FourColor.ReferenceSixStarSupply,
    `FourColor.NativeTwoSeamContinuation.Smaller,
    `FourColor.NativeParallelFiveSixContinuation,
    `FourColor.NativeSingleEarSourceReturn,
    `FourColor.NativeSourceReturnFrontier.single_closed,
    `FourColor.NativeSourceReturnFrontier.supplied]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut all : NameSet := {}
  for root in roots do
    unless (env.find? root).isSome do
      throwError m!"Missing theorem: {root}"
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
        if name == ``FourColor.NativeSourceReturnFrontier.SourceSmaller &&
            !sourceConsumers.contains root then
          throwError m!"Source recursion in geometric theorem: {root}"
        if let some declaration := env.find? name then
          todo := declaration.getUsedConstantsAsSet.toList ++ todo
    if sourceConsumers.contains root then
      for required in [``FourColor.NativeFiveSixSimple.simple,
          ``FourColor.NativeFiveSixSeamSupply.degree_sum,
          ``FourColor.NativeSourceReturnFrontier.SourceSmaller] do
        unless seen.contains required do
          throwError m!"Missing source-return obligation in {root}: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Five/six seam exclusion: {roots.length} roots, {all.toList.length} \
    declarations, standard axioms only. Actual native five/six spheres are \
    simple without colouring assumptions. Joint and single-ear returns need \
    only the explicitly stated source induction premise; no native colouring \
    recursion is retained. Universal source closure and small bases remain open."

#check FourColor.NativeFiveSixSimple.simple
#check FourColor.NativeEarIndependentSourceReturn.closed
