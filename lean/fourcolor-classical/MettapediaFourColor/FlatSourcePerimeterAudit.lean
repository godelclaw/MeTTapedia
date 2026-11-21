import MettapediaFourColor.OriginalWheelFlatBoundary
import Lean.Util.CollectAxioms

/-! Audit of supplied lattice development, original perimeter and the flat residual exclusion. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.FlatSourceDevelopment.supplied,
    ``FourColor.LatticeBoundarySupply.line_count,
    ``FourColor.FlatSourcePorts.injective,
    ``FourColor.SourceDevelopmentBoundary.count,
    ``FourColor.WheelLatticeWidth.wide,
    ``FourColor.WheelSourceLatticeSupport.hat_position,
    ``FourColor.WheelFlatSourcePerimeter.supplied,
    ``FourColor.FlatSourceBoundaryBudget.lower,
    ``FourColor.OriginalWheelFlatBoundary.perimeter,
    ``FourColor.OriginalWheelFlatBoundary.core_lower,
    ``FourColor.OriginalWheelFlatBoundary.no_residual,
    ``FourColor.OriginalWheelFlatBoundary.residual_absorbs_pentagon]
  let forbidden := [`sorryAx, `Lean.ofReduceBool,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.TriangleChainComplete,
    `FourColor.Bulk, `FourColor.Present, `FourColor.Configurations,
    `FourColor.theConfig, `FourColor.theRedpart, `FourColor.Discharge,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `FourColor.P2Replay62, `FourColor.Hypermap.MinimalCounterExample,
    `FourColor.ReferenceEvenWheelExclusion, `FourColor.ReferenceSixStarSupply,
    `FourColor.NativeTwoSeamContinuation.Smaller,
    `FourColor.NativeSourceReturnFrontier.SourceSmaller]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut all : NameSet := {}
  for root in roots do
    let some _ := env.find? root | throwError m!"Missing theorem: {root}"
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
    if root == ``FourColor.OriginalWheelFlatBoundary.no_residual then
      for required in [``FourColor.FlatSourcePhase.aligned,
          ``FourColor.SourceClosedForm.simple_cycle,
          ``FourColor.GraphRegionPotential.exists_potential,
          ``FourColor.FlatSourceVectorForm.closed,
          ``FourColor.LatticeBoundarySupply.line_count,
          ``FourColor.SourceDevelopmentBoundary.injective,
          ``FourColor.WheelSourceLatticeSupport.hat_position,
          ``FourColor.OriginalWheelConnectedFibres.continued_shores,
          ``FourColor.OriginalWheelSourceImage.continued,
          ``FourColor.SourceCollapsedRegionAccount.account,
          ``FourColor.NativeSimpleSaturatedFrontier.remaining_cases] do
        unless seen.contains required do
          throwError m!"Missing actual flat residual obligation: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Flat source perimeter: {roots.length} roots; {all.toList.length} declarations. \
    Standard axioms only. Original geometry supplies integer coordinates, \
    at least thirty crossing darts and native core degree at least eighteen. \
    Every remaining actual simple saturated wheel quotient must have absorbed \
    an original degree-five vertex. Mixed-curvature continuation, source \
    admission on every child and original small bases remain open."

#check FourColor.WheelFlatSourcePerimeter.supplied
#check FourColor.OriginalWheelFlatBoundary.no_residual
#check FourColor.OriginalWheelFlatBoundary.residual_absorbs_pentagon
