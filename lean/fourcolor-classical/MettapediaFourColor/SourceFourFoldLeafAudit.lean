import MettapediaFourColor.SourceFourFoldLeaf
import Lean.Util.CollectAxioms

/-! Audit of source leaf creation by the actual colour-reconstructing four-fold. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.SourceFourFoldLeaf.leaf_birth,
    ``FourColor.SourceFourFoldLeaf.not_leafless,
    ``FourColor.SourceFourFoldLeaf.actual_reduction,
    ``FourColor.SourceFourFoldLeaf.exact_parent_six,
    ``FourColor.SourceFourFoldLeaf.retained_three_parent,
    ``FourColor.SourceFourFoldLeaf.preserving_pair_six]
  let forbidden := [`sorryAx, `Lean.ofReduceBool,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.TriangleChainComplete,
    `FourColor.Bulk, `FourColor.Present, `FourColor.Reduce,
    `FourColor.theConfig, `FourColor.theRedpart, `FourColor.Discharge,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `FourColor.P2Replay62, `FourColor.Hypermap.MinimalCounterExample,
    `FourColor.GraphBackedVertexMinimalTaitCounterexample,
    `FourColor.SourceLowOddHingeFrontier,
    `FourColor.SourceRegionDensity.colourable_or_bound,
    `FourColor.NativeFivePortSourceColouring.colourable_of_cut,
    `FourColor.NativeSevenOdd.colourable,
    `FourColor.checkCert_sound, `FourColor.check_reducible_valid,
    `FourColor.reducibility, `FourColor.reducible_all,
    `FourColor.NativeSourceReturnFrontier.SourceSmaller,
    `FourColor.NativeTwoSeamContinuation.Smaller]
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
    if root == ``FourColor.SourceFourFoldLeaf.actual_reduction then
      for required in [``FourColor.SourceFourFoldLeaf.leaf_birth,
          ``FourColor.NativeSourceFold.source_graph,
          ``FourColor.NativeSourceFoldFibres.connected_fibres,
          ``FourColor.EulerianFourStar.reduced_dart_count,
          ``FourColor.FourFoldFourColouring.reconstruct] do
        unless seen.contains required do
          throwError m!"Missing actual source reduction obligation: {required}"
    if root == ``FourColor.SourceFourFoldLeaf.retained_three_parent then
      unless seen.contains ``FourColor.NativeCoreFourSharedLoss.loss do
        throwError "Missing actual common-neighbour incidence loss"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Source four-fold leaf: {roots.length} roots; {all.toList.length} declarations. \
    Standard axioms only. A legal core fold creates an actual source leaf \
    at its opposite vertex, with the folded hub as its unique core neighbour. \
    This occurs in a spherical reduction with exact source graph image, \
    connected fibres, twelve fewer darts and complete colouring reconstruction. \
    Newly three-valent retained common neighbours have original degree five. \
    Exact parity and an unchanged odd budget make both the new leaf and \
    its parent original six-valent. Plain leaflessness preservation is false; \
    a final-state invariant or \
    compatible compound repair remains a separate obligation."
