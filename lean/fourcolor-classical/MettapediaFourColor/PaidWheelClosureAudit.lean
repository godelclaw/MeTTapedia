import MettapediaFourColor.PaidWheelClosure
import Lean.Util.CollectAxioms

/-! Audit of joint paid-ear reconstruction and both complete native parents. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.NativePaidEarBatch.payment_injective,
    ``FourColor.NativePaidEarBatch.vertex_count,
    ``FourColor.NativePaidEarBatch.dart_count,
    ``FourColor.NativePaidEarBatch.strict_darts,
    ``FourColor.NativePaidEarBatch.payment_loss,
    ``FourColor.NativePaidEarBatch.joint_budget,
    ``FourColor.NativePaidEarBatch.neighbour_near_core,
    ``FourColor.NativePaidEarBatch.frame,
    ``FourColor.NativePaidEarBatch.supplied,
    ``FourColor.NativePaidEarBatch.colourable,
    ``FourColor.PaidWheelClosure.Paired.data,
    ``FourColor.PaidWheelClosure.Paired.child_vertices,
    ``FourColor.PaidWheelClosure.Paired.child_darts,
    ``FourColor.PaidWheelClosure.Paired.original_dart_injective,
    ``FourColor.PaidWheelClosure.Paired.original_dart_edge,
    ``FourColor.PaidWheelClosure.Paired.original_dart_count,
    ``FourColor.PaidWheelClosure.Paired.colourable,
    ``FourColor.PaidWheelClosure.Flexible.data,
    ``FourColor.PaidWheelClosure.Flexible.child_vertices,
    ``FourColor.PaidWheelClosure.Flexible.child_darts,
    ``FourColor.PaidWheelClosure.Flexible.original_dart_injective,
    ``FourColor.PaidWheelClosure.Flexible.original_dart_edge,
    ``FourColor.PaidWheelClosure.Flexible.original_dart_count,
    ``FourColor.PaidWheelClosure.Flexible.colourable,
    ``FourColor.PaidWheelClosure.four_ear_post,
    ``FourColor.PaidWheelClosure.five_ear_post,
    ``FourColor.PaidWheelClosure.four_ear,
    ``FourColor.PaidWheelClosure.five_ear]
  let closed := [``FourColor.NativePaidEarBatch.supplied,
    ``FourColor.NativePaidEarBatch.colourable,
    ``FourColor.PaidWheelClosure.Paired.colourable,
    ``FourColor.PaidWheelClosure.Flexible.colourable,
    ``FourColor.PaidWheelClosure.four_ear_post,
    ``FourColor.PaidWheelClosure.five_ear_post,
    ``FourColor.PaidWheelClosure.four_ear,
    ``FourColor.PaidWheelClosure.five_ear]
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
    `FourColor.NativeSourceReturnFrontier.SourceSmaller]
  let recursive := [``FourColor.NativeSixOdd.Smaller,
    ``FourColor.NativeSevenOdd.Smaller, ``FourColor.NativeEightOdd.Smaller]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut all : NameSet := {}
  for root in roots do
    let some info := env.find? root | throwError m!"Missing theorem: {root}"
    if closed.contains root then
      for name in recursive do
        if info.type.getUsedConstantsAsSet.contains name then
          throwError m!"Recursive colouring premise in {root}: {name}"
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
        if let some declaration := env.find? name then
          todo := declaration.getUsedConstantsAsSet.toList ++ todo
    if closed.contains root then
      for required in [``FourColor.NativeEarBatch.supplied,
          ``FourColor.NativePaidEarBatch.joint_budget,
          ``FourColor.NativeEightOdd.colourable] do
        unless seen.contains required do
          throwError m!"Missing joint reconstruction obligation: {required}"
    if root == ``FourColor.PaidWheelClosure.four_ear then
      for required in [``FourColor.PairedTerminalWheel.reconstruct,
          ``FourColor.FourEarTerminalContinuation.reconstruct,
          ``FourColor.PairedPathRepair.repair] do
        unless seen.contains required do
          throwError m!"Missing four-ear reconstruction stage: {required}"
    if root == ``FourColor.PaidWheelClosure.five_ear then
      for required in [``FourColor.FlexibleWheel.reconstruct,
          ``FourColor.FiveEarFlexibleContinuation.reconstruct] do
        unless seen.contains required do
          throwError m!"Missing five-ear reconstruction stage: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Joint paid-ear closure: {roots.length} roots, {closed.length} closed \
    endpoints, {all.toList.length} declarations. Standard axioms only. Any \
    number of independent paid ears enters the eight-odd domain under the \
    stated actual star-separation and odd-count hypotheses. The actual \
    four-ear and five-ear parents now have complete colourings, with \
    reductions from 41 to 19 and 45 to 21 vertices and 132/144 fewer actual darts. \
    Universal source supply, full source/native induction and independent \
    original small bases remain open."

#check FourColor.PaidWheelClosure.four_ear
#check FourColor.PaidWheelClosure.five_ear
