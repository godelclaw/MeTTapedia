import MettapediaFourColor.TwoTipTipCapComplete
import Lean.Util.CollectAxioms

/-! Audit the supplied joint three-star fold and complete actual tip-cap consumers. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let structural := [``FourColor.NativeAbsorbedFourContinuation.remote_minimum,
    ``FourColor.NativeOppositeRemote.supplied,
    ``FourColor.FiveRimLowerThreeRim.supplied,
    ``FourColor.NativeEightHubTriangleExclusion.supplied,
    ``FourColor.NativeThreeTwoFringe.minimum,
    ``FourColor.NativeThreeTwoFringe.hub_degree,
    ``FourColor.NativeThreeTwoFringe.four_at,
    ``FourColor.NativeThreeTwoFringe.upper,
    ``FourColor.NativeThreeTwoFringe.outside,
    ``FourColor.NativeThreeTwoFringe.odd_budget,
    ``FourColor.TwoTipLongThreeContinuation.port_edge]
  let complete := [``FourColor.TwoTipTipCapComplete.colourable,
    ``FourColor.TwoTipTipCapComplete.shore_with_tip_inequality]
  let conditional := [``FourColor.NativeAbsorbedFourContinuation.colourable,
    ``FourColor.NativeThreeTwoFringeContinuation.colourable,
    ``FourColor.NativeEightHubThreeContinuation.colourable,
    ``FourColor.TwoTipLongThreeContinuation.colourable] ++ complete
  let forbidden := [`sorryAx, `Lean.ofReduceBool,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.TriangleChainComplete,
    `FourColor.Present, `FourColor.Reduce, `FourColor.Configurations,
    `FourColor.theConfig, `FourColor.theRedpart, `FourColor.Discharge,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `FourColor.P2Replay62, `FourColor.Hypermap.MinimalCounterExample,
    `FourColor.checkCert_sound, `FourColor.check_reducible_valid,
    `FourColor.reducibility, `FourColor.reducible_all]
  let recursive := [`FourColor.NativeTwoSeamContinuation.Smaller,
    `FourColor.NativeSourceReturnFrontier.SourceSmaller]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut all : NameSet := {}
  for root in structural ++ conditional do
    unless env.contains root do throwError m!"Missing long three-cap root: {root}"
    let mut todo := [root]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let name := todo.head!
      todo := todo.tail!
      if !seen.contains name then
        seen := seen.insert name
        all := all.insert name
        if forbidden.any (·.isPrefixOf name) then
          throwError m!"Forbidden long three-cap dependency in {root}: {name}"
        if structural.contains root && recursive.any (·.isPrefixOf name) then
          throwError m!"Geometric supply assumes recursive colouring: {root}, {name}"
        if !complete.contains root &&
            (`FourColor.NativeSourceReturnFrontier.SourceSmaller).isPrefixOf name then
          throwError m!"The three-star fold must not require source return: {root}"
        if let some declaration := env.find? name then
          todo := declaration.getUsedConstantsAsSet.toList ++ todo
    if root == ``FourColor.NativeThreeTwoFringeContinuation.colourable then
      for required in [``FourColor.NativeEightHubTriangleExclusion.supplied,
          ``FourColor.NativeOppositeRemote.supplied,
          ``FourColor.NativeTwoFourOddBudget.supplied,
          ``FourColor.NativeAbsorbedFourContinuation.colourable,
          ``FourColor.NativeTwoNormalization.normalize,
          ``FourColor.FourFoldFourColouring.reconstruct,
          ``FourColor.NativeThreeStar.reconstruct,
          ``FourColor.NativeThreeStar.strict_darts] do
        unless seen.contains required do
          throwError m!"Missing actual coordinated reduction dependency: {required}"
    if root == ``FourColor.TwoTipLongThreeContinuation.colourable then
      for required in [``FourColor.TwoTipTipCapProfile.hub_neighbours,
          ``FourColor.TwoTipTipCapProfile.ordinary,
          ``FourColor.TwoTipTipCapContinuation.simple_cap,
          ``FourColor.TwoTipTipCapContinuation.strict_darts,
          ``FourColor.NativeEightHubThreeContinuation.colourable] do
        unless seen.contains required do
          throwError m!"Missing actual long three-cap geometry: {required}"
    if conditional.contains root &&
        !seen.contains `FourColor.NativeTwoSeamContinuation.Smaller then
      throwError m!"Missing explicit native induction in {root}"
    if complete.contains root &&
        !seen.contains `FourColor.NativeSourceReturnFrontier.SourceSmaller then
      throwError m!"Missing explicit source-return induction in {root}"
    if root == ``FourColor.TwoTipTipCapComplete.shore_with_tip_inequality then
      unless seen.contains ``FourColor.FourCycleOrderedFillings.diagonal13 do
        throwError "Missing complete original shore colouring with the tip inequality"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected long three-cap axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Long three cap: {structural.length} independent structural roots and \
    {conditional.length} explicit conditional colouring roots; {all.toList.length} \
    declarations, standard axioms only. Geometry supplies the remote opposite pair. \
    The coordinated deletion and fold absorb the low exception, pay the odd budget, \
    retain complete reconstruction and strictly decrease actual darts. Every \
    repeated-extra tip cap now continues under the two explicit parent inductions. \
    Whole-source Kempe compatibility, induction discharge and universal coverage remain open."
