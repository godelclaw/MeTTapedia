import MettapediaFourColor.NativeEightOddControl
import MettapediaFourColor.NativeBalancedEightCaps
import MettapediaFourColor.OriginalWheelEightOddColouring
import Lean.Util.CollectAxioms

/-! Dependency and endpoint audit for closed eight-odd native colouring. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.NativeFourCoreEarColouring.unmerged_not_three,
    ``FourColor.NativeFourCoreEarColouring.ear_selected,
    ``FourColor.NativeFourCoreEarColouring.odd_drop,
    ``FourColor.NativeFourCoreEarColouring.folded_colour,
    ``FourColor.NativeFourCoreEarColouring.supplied,
    ``FourColor.NativeBoundedSharedEarRepair.supplied,
    ``FourColor.NativeEightOddTwoEar.no_pair,
    ``FourColor.NativeEightOddTwoEar.shared,
    ``FourColor.NativeEightOddTwoEar.supplied,
    ``FourColor.NativeEightOdd.step,
    ``FourColor.NativeEightOdd.colourable_of_low,
    ``FourColor.NativeEightOdd.colourable,
    ``FourColor.NativeEightOddControl.sphere,
    ``FourColor.NativeEightOddControl.odd_exact,
    ``FourColor.NativeEightOddControl.colourable,
    ``FourColor.NativeBalancedEightCaps.raw_colour,
    ``FourColor.NativeBalancedEightCaps.shore_colour,
    ``FourColor.NativeBalancedEightCaps.supplied,
    ``FourColor.NativeBalancedEightCaps.of_six_each,
    ``FourColor.OriginalWheelEightOddColouring.joint_count,
    ``FourColor.OriginalWheelEightOddColouring.native_colour,
    ``FourColor.OriginalWheelEightOddColouring.reconstruct,
    ``FourColor.OriginalWheelEightOddColouring.supplied]
  let closed := [``FourColor.NativeFourCoreEarColouring.supplied,
    ``FourColor.NativeEightOdd.colourable_of_low,
    ``FourColor.NativeEightOdd.colourable,
    ``FourColor.NativeEightOddControl.colourable,
    ``FourColor.NativeBalancedEightCaps.supplied,
    ``FourColor.NativeBalancedEightCaps.of_six_each,
    ``FourColor.OriginalWheelEightOddColouring.native_colour,
    ``FourColor.OriginalWheelEightOddColouring.reconstruct,
    ``FourColor.OriginalWheelEightOddColouring.supplied]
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
          throwError m!"Recursive input in closed endpoint {root}: {name}"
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
    if root == ``FourColor.NativeEightOdd.colourable then
      for required in [``FourColor.NativeEightOdd.colourable_of_low,
          ``FourColor.NativeFourCoreEarColouring.supplied,
          ``FourColor.NativeEightOddTwoEar.supplied,
          ``FourColor.NativeBoundedSharedEarRepair.supplied,
          ``FourColor.NativeBoundedNormalization.normalize,
          ``FourColor.NativeEarBatch.supplied,
          ``FourColor.EulerianFourStarSupply.supplied_fold] do
        unless seen.contains required do
          throwError m!"Missing actual induction branch: {required}"
    if root == ``FourColor.NativeBalancedEightCaps.supplied then
      for required in [``FourColor.NativeEightOdd.colourable,
          ``FourColor.NativeRotationFacialNormalization.reconstruct,
          ``FourColor.CliqueSeparatorColouring.reconstruct] do
        unless seen.contains required do
          throwError m!"Missing complete cap reconstruction: {required}"
    if root == ``FourColor.OriginalWheelEightOddColouring.supplied then
      for required in [``FourColor.NativeEightOdd.colourable,
          ``FourColor.OriginalWheelEightOddColouring.joint_count,
          ``FourColor.SourceExceptionalOddCount.count,
          ``FourColor.OriginalWheelSourceImage.core_fibre,
          ``FourColor.OriginalWheelNativeDomain.reconstruct] do
        unless seen.contains required do
          throwError m!"Missing original-source obligation: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Closed eight-odd induction: {roots.length} roots, {closed.length} closed \
    colouring endpoints, {all.toList.length} declarations. Standard axioms only. \
    Strict actual dart induction discharges every smaller-colouring premise. \
    Consumers include a literal eight-odd sphere, balanced actual caps and \
    original wheel entries absorbing four pentagons. Universal twelve-odd \
    continuation, independent small original sources and higher-degree \
    coverage remain open."

#check FourColor.NativeEightOdd.colourable
#check FourColor.OriginalWheelEightOddColouring.supplied
