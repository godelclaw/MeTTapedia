import MettapediaFourColor.TwoTipHubCapAdmission
import Lean.Util.CollectAxioms

/-! Dependency audit separating independent cap admission from conditional colouring. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let constructive := [``FourColor.GraphFaceSideSpokes.injective,
    ``FourColor.GraphFaceSideSpokes.kept,
    ``FourColor.GraphFaceSideSpokes.count,
    ``FourColor.GraphFaceSideSpokes.change_iff,
    ``FourColor.GraphFaceSideSpokes.four_cut,
    ``FourColor.TwoCutCyclicCount.six_four,
    ``FourColor.TwoCutCyclicCount.ten_arcs,
    ``FourColor.FourCycleOppositeSpokes.cut_spokes,
    ``FourColor.FourCycleOppositeSpokes.degree_four,
    ``FourColor.TwoTipShoreTipDegrees.first_tip,
    ``FourColor.TwoTipShoreTipDegrees.second_tip,
    ``FourColor.TwoTipShoreHubDegrees.cut_spokes,
    ``FourColor.TwoTipShoreHubDegrees.possibilities,
    ``FourColor.TwoTipShoreHubDegrees.even_and_bounds,
    ``FourColor.TriangularFlipHubAdjacency.adjacent_iff,
    ``FourColor.NativeQuadrilateralDegrees.endpoint_one,
    ``FourColor.NativeQuadrilateralDegrees.degree,
    ``FourColor.QuadrilateralFillingDegrees.point_surjective,
    ``FourColor.QuadrilateralFillingDegrees.degree,
    ``FourColor.QuadrilateralFillingDegrees.adjacent,
    ``FourColor.NativeTwoFourOddBudget.supplied,
    ``FourColor.NativeTwoFourOddBudget.eleven,
    ``FourColor.QuadrilateralHubCapFrame.boundary_degrees,
    ``FourColor.QuadrilateralHubCapFrame.profile,
    ``FourColor.QuadrilateralHubCapFrame.minimum,
    ``FourColor.QuadrilateralHubCapFrame.upper,
    ``FourColor.QuadrilateralHubCapFrame.remote,
    ``FourColor.QuadrilateralHubCapFrame.odd_budget,
    ``FourColor.QuadrilateralHubCapFrame.low,
    ``FourColor.TwoTipHubCapAdmission.interior,
    ``FourColor.TwoTipHubCapAdmission.admitted,
    ``FourColor.TwoTipHubCapAdmission.strict_darts]
  let conditional := [``FourColor.TwoTipHubCapAdmission.colourable,
    ``FourColor.TwoTipHubCapAdmission.shore_with_hub_inequality]
  let forbidden := [`sorryAx, `Lean.ofReduceBool,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.TriangleChainComplete,
    `FourColor.Present, `FourColor.Reduce, `FourColor.Configurations,
    `FourColor.theConfig, `FourColor.theRedpart, `FourColor.Discharge,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `FourColor.P2Replay62, `FourColor.Hypermap.MinimalCounterExample,
    `FourColor.GraphBackedVertexMinimalTaitCounterexample,
    `FourColor.checkCert_sound, `FourColor.check_reducible_valid,
    `FourColor.reducibility, `FourColor.reducible_all,
    `FourColor.NativeSourceReturnFrontier.SourceSmaller]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut all : NameSet := {}
  for root in constructive ++ conditional do
    unless env.contains root do throwError m!"Missing actual hub cap root: {root}"
    let mut todo := [root]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let name := todo.head!
      todo := todo.tail!
      if !seen.contains name then
        seen := seen.insert name
        all := all.insert name
        if forbidden.any (·.isPrefixOf name) then
          throwError m!"Forbidden actual hub cap dependency in {root}: {name}"
        if !conditional.contains root &&
            (`FourColor.NativeTwoSeamContinuation.Smaller).isPrefixOf name then
          throwError m!"Admission assumes recursive colouring in {root}: {name}"
        if let some declaration := env.find? name then
          todo := declaration.getUsedConstantsAsSet.toList ++ todo
    if root == ``FourColor.TwoTipHubCapAdmission.admitted then
      for required in [``FourColor.QuadrilateralHubCapFrame.profile,
          ``FourColor.QuadrilateralHubCapFrame.remote,
          ``FourColor.NativeTwoFourOddBudget.eleven,
          ``FourColor.TwoTipShoreHubDegrees.even_and_bounds,
          ``FourColor.TwoTipShoreTipDegrees.first_tip,
          ``FourColor.TwoTipShoreTipDegrees.second_tip] do
        unless seen.contains required do
          throwError m!"Missing actual degree or parity supply: {required}"
    if conditional.contains root then
      for required in [``FourColor.NativeTwoSeamContinuation.Smaller,
          ``FourColor.TwoTipHubCapAdmission.admitted,
          ``FourColor.TwoTipHubCapAdmission.strict_darts] do
        unless seen.contains required do
          throwError m!"Missing explicit conditional cap consumer in {root}: {required}"
    if root == ``FourColor.TwoTipHubCapAdmission.shore_with_hub_inequality then
      unless seen.contains ``FourColor.FourCycleOrderedFillings.diagonal02 do
        throwError "Missing actual original hub diagonal colouring transport"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected actual hub cap axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Actual repeated-extra hub cap: {constructive.length} independent \
    geometric roots and {conditional.length} explicit conditional colouring \
    roots; {all.toList.length} declarations, standard axioms only. Both \
    facial sides have strict admitted hub-diagonal caps with at most eleven \
    odd noncore vertices. Only conditional colouring roots use the parent \
    strict induction. The other diagonal, exhaustive native continuation \
    and universal five/six colouring remain open."
