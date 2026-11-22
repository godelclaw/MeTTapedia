import MettapediaFourColor.TwoTipTipCapContinuation
import Lean.Util.CollectAxioms

/-! Audit endpoint simplicity, geometric admission and explicit source return. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let constructive := [``FourColor.TriangularFlipSimplicity.simple,
    ``FourColor.QuadrilateralFillingSimplicity.simple_of_absent,
    ``FourColor.QuadrilateralFillingSimplicity.ordered_simple,
    ``FourColor.QuadrilateralSourceReturn.simple_cap,
    ``FourColor.QuadrilateralSourceReturn.geometry,
    ``FourColor.QuadrilateralSourceReturn.profile,
    ``FourColor.QuadrilateralTipCapFrame.geometry,
    ``FourColor.QuadrilateralTipCapFrame.boundary_degrees,
    ``FourColor.QuadrilateralTipCapFrame.profile,
    ``FourColor.QuadrilateralTipCapFrame.boundary_near,
    ``FourColor.QuadrilateralTipCapFrame.remote,
    ``FourColor.QuadrilateralTipCapFrame.odd_budget,
    ``FourColor.QuadrilateralTipCapFrame.low,
    ``FourColor.TwoTipTipCapContinuation.simple_cap,
    ``FourColor.TwoTipTipCapContinuation.strict_darts,
    ``FourColor.TwoTipTipCapContinuation.short_admitted]
  let conditional := [``FourColor.QuadrilateralSourceReturn.colourable,
    ``FourColor.TwoTipTipCapContinuation.short_colourable,
    ``FourColor.TwoTipTipCapContinuation.short_shore_with_tip_inequality]
  let forbidden := [`sorryAx, `Lean.ofReduceBool,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.TriangleChainComplete,
    `FourColor.Present, `FourColor.Reduce, `FourColor.Configurations,
    `FourColor.theConfig, `FourColor.theRedpart, `FourColor.Discharge,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `FourColor.P2Replay62, `FourColor.Hypermap.MinimalCounterExample,
    `FourColor.GraphBackedVertexMinimalTaitCounterexample,
    `FourColor.checkCert_sound, `FourColor.check_reducible_valid,
    `FourColor.reducibility, `FourColor.reducible_all]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut all : NameSet := {}
  for root in constructive ++ conditional do
    unless env.contains root do throwError m!"Missing tip cap root: {root}"
    let mut todo := [root]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let name := todo.head!
      todo := todo.tail!
      if !seen.contains name then
        seen := seen.insert name
        all := all.insert name
        if forbidden.any (·.isPrefixOf name) then
          throwError m!"Forbidden tip cap dependency in {root}: {name}"
        if !conditional.contains root &&
            ([`FourColor.NativeTwoSeamContinuation.Smaller,
              `FourColor.NativeSourceReturnFrontier.SourceSmaller].any (·.isPrefixOf name)) then
          throwError m!"Geometric tip cap root assumes colouring induction: {root}, {name}"
        if let some declaration := env.find? name then
          todo := declaration.getUsedConstantsAsSet.toList ++ todo
    if root == ``FourColor.QuadrilateralFillingSimplicity.ordered_simple then
      unless seen.contains ``FourColor.TriangularFlipSimplicity.simple do
        throwError "Missing actual native endpoint uniqueness under the flip"
    if root == ``FourColor.QuadrilateralSourceReturn.colourable then
      for required in [``FourColor.QuadrilateralFillingSimplicity.ordered_simple,
          ``FourColor.NativeSimpleRealization.dartEquiv,
          ``FourColor.NativeSimpleRealization.degree,
          ``FourColor.NativeSimpleRealization.sphere,
          ``FourColor.NativeSourceReturnFrontier.SourceSmaller] do
        unless seen.contains required do
          throwError m!"Missing actual simple source return: {required}"
      if seen.contains ``FourColor.NativeTwoSeamContinuation.Smaller then
        throwError "The pure five/six source return must not assume native continuation"
    if root == ``FourColor.TwoTipTipCapContinuation.short_admitted then
      for required in [``FourColor.QuadrilateralTipCapFrame.profile,
          ``FourColor.QuadrilateralTipCapFrame.remote,
          ``FourColor.NativeUpperSixOddBudget.supplied,
          ``FourColor.QuadrilateralTipCapFrame.low] do
        unless seen.contains required do
          throwError m!"Missing independent tip cap admission field: {required}"
    if conditional.contains root && root != ``FourColor.QuadrilateralSourceReturn.colourable then
      for required in [``FourColor.NativeTwoSeamContinuation.Smaller,
          ``FourColor.NativeSourceReturnFrontier.SourceSmaller,
          ``FourColor.TwoTipTipCapContinuation.short_admitted,
          ``FourColor.TwoTipTipCapContinuation.strict_darts,
          ``FourColor.QuadrilateralSourceReturn.colourable] do
        unless seen.contains required do
          throwError m!"Missing explicit two-branch tip cap consumer: {required}"
    if root == ``FourColor.TwoTipTipCapContinuation.short_shore_with_tip_inequality then
      unless seen.contains ``FourColor.FourCycleOrderedFillings.diagonal13 do
        throwError "Missing the original source tip inequality"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected tip cap axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Tip diagonal: {constructive.length} independent geometric roots and \
    {conditional.length} explicit conditional colouring roots; {all.toList.length} \
    declarations, standard axioms only. Short shores have actual native admission \
    or an endpoint-simple five/six source return, with strict native darts and \
    complete shore colouring transport. Long shores, both induction discharges \
    and universal five/six closure remain open."
