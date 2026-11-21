import MettapediaFourColor.FlatSourcePhase
import Lean.Util.CollectAxioms

/-! Audit of source-supplied signed loop integration and common direction phases. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.SignedFaceBoundary.divergence,
    ``FourColor.SignedFaceBoundary.turn,
    ``FourColor.SignedCycleOrientation.constant,
    ``FourColor.SourceSignedCycleFilling.exists_filling,
    ``FourColor.DartFaceStokes.stokes,
    ``FourColor.CycleFaceStokes.integral_zero,
    ``FourColor.GraphWalkIntegral.closed_of_simple,
    ``FourColor.SourceClosedForm.simple_cycle,
    ``FourColor.FlatSourceLoop.simple_loop,
    ``FourColor.FlatSourceLoop.closed_walk,
    ``FourColor.GraphRegionPotential.exists_potential,
    ``FourColor.FlatSourcePhase.supplied,
    ``FourColor.FlatSourcePhase.aligned]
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
    if root == ``FourColor.FlatSourcePhase.aligned then
      for required in [``FourColor.SourceCycleFaceFilling.exists_filling,
          ``FourColor.SignedFaceBoundary.divergence,
          ``FourColor.SignedCycleOrientation.constant,
          ``FourColor.DartFaceStokes.stokes,
          ``FourColor.SourceClosedForm.simple_cycle,
          ``FourColor.GraphWalkIntegral.closed_of_simple,
          ``FourColor.TriangularFaceCurl.curl,
          ``FourColor.FlatStarConnection.connection_face,
          ``FourColor.FlatSourceLoop.closed_walk,
          ``FourColor.GraphRegionPotential.exists_potential,
          ``FourColor.EulerianSimpleColouring.degree] do
        unless seen.contains required do
          throwError m!"Missing supplied phase obligation: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Source flat phase: {roots.length} roots; {all.toList.length} declarations. \
    Standard axioms only. Connected original shores and degree-six source stars \
    supply zero closed-walk periods and a common six-direction phase. \
    Integer coordinates, the perimeter bound, saturated continuation and \
    universal source colouring remain open."

#check FourColor.FlatSourceLoop.closed_walk
#check FourColor.FlatSourcePhase.aligned
