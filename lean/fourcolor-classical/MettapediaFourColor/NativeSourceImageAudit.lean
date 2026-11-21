import MettapediaFourColor.OriginalWheelSourceImage
import MettapediaFourColor.NativeSourceFold
import MettapediaFourColor.NativeSimpleSaturatedFrontier
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.NativeParallelCapQuotient.graph,
    ``FourColor.NativeParallelCapQuotient.core_fibre,
    ``FourColor.NativeParallelCapQuotient.source_graph,
    ``FourColor.NativeParallelCapQuotient.source_region,
    ``FourColor.NativeParallelCapQuotient.source_outside_injective,
    ``FourColor.NativeSourceNormalization.two_graph,
    ``FourColor.NativeSourceNormalization.normalize,
    ``FourColor.NativeSourceFold.graph,
    ``FourColor.NativeSourceFold.source_graph,
    ``FourColor.NativeSourceThree.graph,
    ``FourColor.NativeSourceThree.source_graph,
    ``FourColor.NativeSubmapReductionLift.source_lift,
    ``FourColor.NativeOneSidedParallel.supplied,
    ``FourColor.NativeOneSidedParallel.from_source,
    ``FourColor.OriginalWheelSourceImage.graph,
    ``FourColor.OriginalWheelSourceImage.core_fibre,
    ``FourColor.OriginalWheelSourceImage.continued,
    ``FourColor.NativeSimpleSaturatedFrontier.supplied]
  let forbidden := [`sorryAx, `Lean.ofReduceBool,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.TriangleChainComplete,
    `FourColor.Bulk, `FourColor.Present, `FourColor.Configurations,
    `FourColor.theConfig, `FourColor.theRedpart, `FourColor.Discharge,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `FourColor.P2Replay62, `FourColor.Hypermap.MinimalCounterExample,
    `FourColor.ReferenceEvenWheelExclusion, `FourColor.ReferenceSixStarSupply]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut all : NameSet := {}
  for root in roots do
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
    if [``FourColor.NativeOneSidedParallel.supplied,
        ``FourColor.NativeOneSidedParallel.from_source].contains root then
      let some info := env.find? root | throwError m!"Missing theorem: {root}"
      for name in [``FourColor.NativeTwoSeamContinuation.Smaller,
          ``FourColor.NativeSourceReturnFrontier.SourceSmaller] do
        if info.type.getUsedConstantsAsSet.contains name || seen.contains name then
          throwError m!"Recursive interface remains in supplied source reduction: {name}"
      for required in [``FourColor.NativeSevenOdd.colourable,
        ``FourColor.NativeSourceNormalization.normalize,
        ``FourColor.NativeParallelCapQuotient.graph,
        ``FourColor.NativeSubmapReductionLift.source_lift,
        ``FourColor.NativeOneSidedParallel.reconstruct] do
        unless seen.contains required do
          throwError m!"Missing actual source interpretation or reconstruction: {required}"
    if root == ``FourColor.NativeSimpleSaturatedFrontier.supplied then
      unless seen.contains ``FourColor.NativeSubmapReductionLift.source_lift do
        throwError "Saturated frontier does not use the exact source graph reduction"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Native source graph transport: {roots.length} roots; \
    {all.toList.length} declarations. Standard axioms only. Actual wheel \
    entry, two-star cleanup, three-star deletion, four-folds and parallel \
    caps retain exact source graph images. One-sided cuts preserve the \
    source image, marked core, actual darts, complete shared colourings \
    and strict descent. Connected source fibres, curvature development \
    through every branch, universal continuation and original small bases \
    remain separate geometric obligations."

#check FourColor.NativeOneSidedParallel.from_source
#check FourColor.OriginalWheelSourceImage.graph
