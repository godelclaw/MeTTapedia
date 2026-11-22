import MettapediaFourColor.OriginalTwoTipEarFrontier
import MettapediaFourColor.TwoTipBoundaryControl
import Lean.Util.CollectAxioms

/-! Audit of actual paired-cycle supply and the scoped boundary-only obstruction. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let geometric := [``FourColor.PairedCycleHoles.adjacent_cancel,
    ``FourColor.PairedCycleHoles.tips_cancel,
    ``FourColor.PairedCycleHoles.even_paths,
    ``FourColor.NativeFourEarMixedLink.index_injective,
    ``FourColor.NativeFourEarMixedLink.paired,
    ``FourColor.NativeFourEarMixedLink.covers,
    ``FourColor.NativeFourEarMixedLink.even_paths,
    ``FourColor.NativeFourEarMixedTips.tips_eq,
    ``FourColor.NativeFourEarMixedTips.other_five,
    ``FourColor.NativeFourEarTwoTipFrontier.Ordered,
    ``FourColor.TwoTipBoundaryControl.sphere,
    ``FourColor.TwoTipBoundaryControl.rim_reading,
    ``FourColor.TwoTipBoundaryControl.rim_degrees,
    ``FourColor.TwoTipBoundaryControl.rim_chordless,
    ``FourColor.TwoTipBoundaryControl.outer_degrees,
    ``FourColor.TwoTipBoundaryControl.hat_reading,
    ``FourColor.TwoTipBoundaryControl.not_independent,
    ``FourColor.TwoTipBoundaryControl.far_three,
    ``FourColor.TwoTipBoundaryControl.far_threes,
    ``FourColor.TwoTipBoundaryControl.outside_profile,
    ``FourColor.TwoTipBoundaryControl.not_five_six]
  let conditional := [``FourColor.NativeFourEarTwoTipFrontier.supplied,
    ``FourColor.OriginalTwoTipEarFrontier.supplied]
  let roots := geometric ++ conditional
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
  let recursion := [`FourColor.NativeTwoSeamContinuation.Smaller,
    `FourColor.NativeSourceReturnFrontier.SourceSmaller]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut all : NameSet := {}
  for root in roots do
    unless env.contains root do throwError m!"Missing two-tip geometric frontier: {root}"
    let mut todo := [root]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let name := todo.head!
      todo := todo.tail!
      if !seen.contains name then
        seen := seen.insert name
        all := all.insert name
        if forbidden.any (·.isPrefixOf name) then
          throwError m!"Forbidden two-tip geometric frontier dependency in {root}: {name}"
        if geometric.contains root && recursion.any (·.isPrefixOf name) then
          throwError m!"Recursive colouring hidden in two-tip geometry: {root}"
        if let some declaration := env.find? name then
          todo := declaration.getUsedConstantsAsSet.toList ++ todo
    if root == ``FourColor.NativeFourEarTwoTipFrontier.supplied then
      for required in [``FourColor.NativeMixedEarFrontier.supplied,
          ``FourColor.NativeFourEarMixedTips.tips_eq,
          ``FourColor.NativeFourEarMixedLink.even_paths,
          ``FourColor.PairedCycleHoles.even_paths,
          ``FourColor.CoreTenWheelChordContinuation.colourable_or_chordless,
          ``FourColor.NativeSimpleRealization.sphere,
          ``FourColor.NativeEarBatch.Form.dart_count] do
        unless seen.contains required do
          throwError m!"Missing actual ordered two-tip supplier: {required}"
    if root == ``FourColor.OriginalTwoTipEarFrontier.supplied then
      for required in [``FourColor.NativeFourEarTwoTipFrontier.supplied,
          ``FourColor.OriginalMixedEarFrontier.supplied,
          ``FourColor.OriginalWheelNativeDomain.reconstruct] do
        unless seen.contains required do
          throwError m!"Missing original two-tip consumer: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected two-tip geometric frontier axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Actual two-tip geometric frontier: {roots.length} roots, \
    {all.toList.length} declarations. Standard axioms only. Actual disjoint \
    ear pairs supply even paths in the child rotation and an original-source \
    consumer. The boundary-only independence implication is physically false \
    on a checked sphere with two far degree-three vertices. Such vertices \
    are excluded by the actual source hypotheses. Attachment independence, \
    next quotient admission, full induction and original small bases remain open."

#check FourColor.NativeFourEarTwoTipFrontier.supplied
#check FourColor.OriginalTwoTipEarFrontier.supplied
#check FourColor.TwoTipBoundaryControl.not_independent
