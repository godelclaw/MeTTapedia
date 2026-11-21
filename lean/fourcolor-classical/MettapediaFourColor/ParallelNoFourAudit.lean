import MettapediaFourColor.OriginalWheelNineOddParallelColouring
import MettapediaFourColor.ThreeTipFourFringeObstruction
import Lean.Util.CollectAxioms

/-! Audit of strict parallel progress, complete repair and the four-fringe control. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.ParallelSeamOddCurvature.two_interior,
    ``FourColor.NativeParallelNoFourDrop.off_seam_profile,
    ``FourColor.NativeParallelNoFourDrop.both_strict,
    ``FourColor.NativeParallelNoFourDrop.strict_darts,
    ``FourColor.ParallelNoFourColouring.raw_colour,
    ``FourColor.ParallelNoFourColouring.colourable,
    ``FourColor.ParallelNoFourColouring.supplied,
    ``FourColor.OriginalWheelNineOddParallelColouring.native_colour,
    ``FourColor.OriginalWheelNineOddParallelColouring.supplied,
    ``FourColor.ThreeTipFourFringeObstruction.geometry,
    ``FourColor.ThreeTipFourFringeObstruction.edge,
    ``FourColor.ThreeTipFourFringeObstruction.tip_three,
    ``FourColor.ThreeTipFourFringeObstruction.other_four,
    ``FourColor.ThreeTipFourFringeObstruction.interior_single,
    ``FourColor.ThreeTipFourFringeObstruction.fails_two_interior]
  let colouring := [``FourColor.ParallelNoFourColouring.raw_colour,
    ``FourColor.ParallelNoFourColouring.colourable,
    ``FourColor.ParallelNoFourColouring.supplied,
    ``FourColor.OriginalWheelNineOddParallelColouring.native_colour,
    ``FourColor.OriginalWheelNineOddParallelColouring.supplied]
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
    if root == ``FourColor.ParallelNoFourColouring.raw_colour &&
        info.getUsedConstantsAsSet.contains ``FourColor.NativeSixOdd.parallel_supplied then
      throwError "New cap step calls a conditional parallel continuation directly"
    if colouring.contains root then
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
    if colouring.contains root then
      for required in [``FourColor.NativeParallelNoFourDrop.both_strict,
          ``FourColor.ParallelSeamOddCurvature.two_interior,
          ``FourColor.NativeEightOdd.colourable] do
        unless seen.contains required do
          throwError m!"Missing strict cap obligation in {root}: {required}"
    if root == ``FourColor.OriginalWheelNineOddParallelColouring.supplied then
      unless seen.contains ``FourColor.OriginalWheelNativeDomain.reconstruct do
        throwError "Missing complete original source reconstruction"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Parallel progress without four-fringe: {roots.length} roots, \
    {all.toList.length} declarations, standard axioms only. Both actual caps \
    have strictly fewer darts and strictly smaller odd budgets. Nine-odd \
    inputs reconstruct complete colourings without recursive colouring \
    premises. The original wheel consumer has explicit geometric hypotheses. \
    The triangular bipyramid refutes omitting the degree condition. \
    Universal source continuation and independent small bases remain open."

#check FourColor.ParallelNoFourColouring.supplied
#check FourColor.OriginalWheelNineOddParallelColouring.supplied
