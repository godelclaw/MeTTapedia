import MettapediaFourColor.SourcePaidFoldContinuation
import Lean.Util.CollectAxioms

/-! Audit of the actual source-preserving paid ear and legal core-fold composite. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.NativeCoreFourSharedLoss.loss,
    ``FourColor.OriginalLowOddPaidFold.data,
    ``FourColor.OriginalLowOddPaidFold.readback,
    ``FourColor.OriginalLowOddPaidFold.source_single,
    ``FourColor.OriginalLowOddPaidFold.source_graph,
    ``FourColor.OriginalLowOddPaidFold.source_fibres,
    ``FourColor.OriginalLowOddPaidFold.source_onto,
    ``FourColor.OriginalLowOddPaidFold.dart_count,
    ``FourColor.OriginalLowOddPaidFold.reconstruct,
    ``FourColor.OriginalLowOddPaidFold.odd_budget,
    ``FourColor.OriginalLowOddPaidFold.upper,
    ``FourColor.OriginalLowOddPaidFold.remote,
    ``FourColor.OriginalLowOddTwoCleanup.original_away,
    ``FourColor.OriginalLowOddTwoCleanup.step,
    ``FourColor.OriginalLowOddTwoCleanup.readback,
    ``FourColor.OriginalLowOddTwoCleanup.normalize,
    ``FourColor.SourcePaidFoldContinuation.supplied]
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
    `FourColor.NativeTwoSeamContinuation.Smaller,
    `FourColor.SourceRegionDensity.colourable_or_bound,
    `FourColor.NativeFivePortSourceColouring.colourable_of_cut,
    `FourColor.NativeSevenOdd.colourable]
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
        if let some info := env.find? name then
          todo := info.getUsedConstantsAsSet.toList ++ todo
    if root == ``FourColor.OriginalLowOddPaidFold.data then
      unless seen.contains ``FourColor.NativeCoreFourSharedLoss.loss do
        throwError "Missing actual degree loss for the newly odd original-six vertex"
    if root == ``FourColor.OriginalLowOddPaidFold.reconstruct then
      for required in [``FourColor.NativeThreeStar.reconstruct,
          ``FourColor.FourFoldFourColouring.reconstruct] do
        unless seen.contains required do
          throwError m!"Missing shared complete colouring reconstruction: {required}"
    if root == ``FourColor.OriginalLowOddPaidFold.source_fibres then
      for required in [``FourColor.NativeSourceThreeFibres.connected_fibres,
          ``FourColor.NativeSourceFoldFibres.connected_fibres] do
        unless seen.contains required do
          throwError m!"Missing actual composite source fibres: {required}"
    if root == ``FourColor.OriginalLowOddTwoCleanup.normalize then
      for required in [``FourColor.NativeSimpleNormalization.selected,
          ``FourColor.NativeSourceNormalization.prepend,
          ``FourColor.OriginalLowOddTwoCleanup.step,
          ``FourColor.OriginalLowOddTwoCleanup.readback] do
        unless seen.contains required do
          throwError m!"Missing supplied original labels along actual cleanup: {required}"
      if seen.contains ``FourColor.NativeSourceNormalization.normalize then
        throwError "Actual low-odd cleanup must supply its invariant in its own recursion"
    if root == ``FourColor.SourcePaidFoldContinuation.supplied then
      for required in [``FourColor.OriginalLowOddPaidFold.data,
          ``FourColor.OriginalLowOddPaidFold.readback,
          ``FourColor.OriginalLowOddPaidFold.source_graph,
          ``FourColor.OriginalLowOddPaidFold.source_fibres,
          ``FourColor.OriginalLowOddPaidFold.source_single,
          ``FourColor.OriginalLowOddPaidFold.dart_count,
          ``FourColor.OriginalLowOddPaidFold.reconstruct,
          ``FourColor.OriginalLowOddTwoCleanup.normalize] do
        unless seen.contains required do
          throwError m!"Missing actual normalized source consumer: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Paid ear and core fold: {roots.length} roots; \
    {all.toList.length} declarations. Standard axioms only. The composite \
    operation retains actual original labels, exact graph image, singleton \
    exterior and connected fibres. It removes eighteen actual darts, \
    lowers the odd budget by at least one and reconstructs one complete \
    original native colouring. Actual two-star cleanup supplies original \
    labels through marker changes, and the consumer supplies an admitted \
    normalized smaller source child. The legal-fold branch is explicit; other \
    orientations, chord/cap alternatives, universal source admission and \
    original small bases remain separate."

#check FourColor.OriginalLowOddPaidFold.data
#check FourColor.OriginalLowOddPaidFold.dart_count
#check FourColor.SourcePaidFoldContinuation.supplied
