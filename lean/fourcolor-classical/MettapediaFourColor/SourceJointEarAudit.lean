import MettapediaFourColor.SourceJointEarColouring
import Lean.Util.CollectAxioms

/-! Audit of joint ear quotients and the closed two-ear original-source branch. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.SourceJointEarAbsorption.core_fibre,
    ``FourColor.SourceJointEarAbsorption.projected_edge,
    ``FourColor.SourceJointEarAbsorption.graph,
    ``FourColor.SourceJointEarAbsorption.connected_fibres,
    ``FourColor.SourceJointEarAbsorption.simple,
    ``FourColor.SourceJointEarAbsorption.core_degree,
    ``FourColor.SourceJointEarAbsorption.source_graph,
    ``FourColor.SourceJointEarAbsorption.source_fibres,
    ``FourColor.SourceJointEarAbsorption.source_single,
    ``FourColor.NativeEarBatch.supplied,
    ``FourColor.NativeEarBatch.strict,
    ``FourColor.SourceJointEarColouring.ear_budget,
    ``FourColor.SourceJointEarColouring.colourable,
    ``FourColor.SourceJointEarColouring.supplied_two_ear]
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
    if root == ``FourColor.SourceJointEarColouring.supplied_two_ear then
      for required in [``FourColor.NativeEarBatch.supplied,
          ``FourColor.SourceJointEarAbsorption.source_graph,
          ``FourColor.SourceJointEarAbsorption.source_fibres,
          ``FourColor.SourceJointEarAbsorption.source_single,
          ``FourColor.SourceJointEarAbsorption.core_degree,
          ``FourColor.SourceJointEarColouring.ear_budget,
          ``FourColor.SourceLowOddColouring.outside_card,
          ``FourColor.SourceRegionDensity.colourable_or_bound] do
        unless seen.contains required do
          throwError m!"Missing actual joint source obligation: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Joint ear source closure: {roots.length} roots; \
    {all.toList.length} declarations. Standard axioms only. Geometry supplies \
    the actual simultaneous spherical quotient; connected source fibres and \
    exact exterior labels compose. The two-ear source theorem colours the \
    original five/six sphere without recursive colouring inputs. The batch \
    construction retains the complete shared reconstruction and actual \
    strict dart descent. Universal source-history admission, three-or-more-ear \
    saturation and independent original small bases remain open."

#check FourColor.SourceJointEarColouring.supplied_two_ear
