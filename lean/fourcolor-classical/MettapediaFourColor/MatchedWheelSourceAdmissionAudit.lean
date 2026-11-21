import MettapediaFourColor.SourceEarWheelContinuation
import Lean.Util.CollectAxioms

/-! Audit of source admission through actual wheel and joint ear-wheel reductions. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.MatchedWheelSourceAncestry.no_one_loss,
    ``FourColor.MatchedWheelSourceAncestry.five_parent,
    ``FourColor.MatchedWheelSourceAncestry.original_outside,
    ``FourColor.MatchedWheelSourceAncestry.data,
    ``FourColor.MatchedWheelSourceAncestry.readback,
    ``FourColor.MatchedWheelSourceContinuation.connected_fibres,
    ``FourColor.MatchedWheelSourceContinuation.graph_image,
    ``FourColor.MatchedWheelSourceContinuation.strict_darts,
    ``FourColor.MatchedWheelSourceContinuation.reconstruct,
    ``FourColor.MatchedWheelSourceContinuation.supplied,
    ``FourColor.SourceEarWheelExterior.original_away,
    ``FourColor.SourceEarWheelExterior.degree_preserved,
    ``FourColor.SourceEarWheelExterior.graph_degree,
    ``FourColor.SourceEarWheelExterior.odd,
    ``FourColor.SourceEarWheelExterior.upper,
    ``FourColor.SourceEarWheelExterior.readback,
    ``FourColor.SourceEarWheelContinuation.supplied]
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
    `FourColor.NativeSevenOdd.colourable,
    `FourColor.EulerianSimpleColouring.three_colourable,
    `FourColor.EulerianSimpleColouring.four_colourable]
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
    let mut required : List Name := []
    if root == ``FourColor.MatchedWheelSourceAncestry.no_one_loss then
      required := [``FourColor.MatchedWheelFreeIncidence.free_digons_at_least_two,
        ``FourColor.MatchedWheelFacialCounts.outside_exact,
        ``FourColor.MatchedWheelFacialCounts.degree_balance]
    if root == ``FourColor.MatchedWheelSourceAncestry.data then
      required := [``FourColor.MatchedWheelSourceAncestry.five_parent,
        ``FourColor.MatchedWheelOddBudget.original_injective]
    if root == ``FourColor.MatchedWheelSourceContinuation.reconstruct then
      required := [``FourColor.MatchedWheelFacialNormalization.reconstruct,
        ``FourColor.JointWheelReconstruction.reconstruct]
    if root == ``FourColor.MatchedWheelSourceContinuation.supplied then
      required := [``FourColor.MatchedWheelSourceAncestry.data,
        ``FourColor.MatchedWheelSourceAncestry.readback,
        ``FourColor.MatchedWheelSourceContinuation.graph_image,
        ``FourColor.MatchedWheelSourceContinuation.strict_darts,
        ``FourColor.MatchedWheelSourceContinuation.reconstruct,
        ``FourColor.MatchedWheelOccurrence.Data.cluster_connected]
    if root == ``FourColor.SourceEarWheelContinuation.supplied then
      required := [``FourColor.SourceEarWheelExterior.degree_preserved,
        ``FourColor.SourceEarWheelExterior.odd,
        ``FourColor.SourceEarWheelExterior.readback,
        ``FourColor.SourceJointEarAbsorption.source_graph,
        ``FourColor.SourceJointEarAbsorption.source_single,
        ``FourColor.SourceJointEarAbsorption.source_fibres,
        ``FourColor.MatchedWheelSourceContinuation.supplied,
        ``FourColor.NativeEarBatch.Form.dart_count,
        ``FourColor.NativeEarBatch.Form.reconstruct]
    for name in required do
      unless seen.contains name do
        throwError m!"Missing geometric or constructive dependency in {root}: {name}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Matched-wheel and joint-ear source admission: {roots.length} roots; \
    {all.toList.length} declarations. Standard axioms only. Existing exact \
    lost-incidence geometry excludes loss of one, including core-parallel \
    outputs. Only retained exterior ancestry is required. Actual ear deletion \
    preserves that ancestry outside every following wheel at its core. The \
    composite supplies original labels, readback, exact graph image, connected \
    fibres, singleton exterior, strict actual dart descent and complete shared \
    reconstruction. Universal wheel supply, the twelve-odd resource budget, \
    full recursive closure and original small bases remain separate."

#check FourColor.MatchedWheelSourceAncestry.no_one_loss
#check FourColor.SourceEarWheelContinuation.supplied
