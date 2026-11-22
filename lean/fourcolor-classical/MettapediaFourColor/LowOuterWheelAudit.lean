import MettapediaFourColor.TwoTipTipCapDecision
import Lean.Util.CollectAxioms

/-! Audit geometric parity selection, actual quotients and conditional cap consumers. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let constructive := [``FourColor.NativeAnnulusPassages.boundary_injective_lower_four,
    ``FourColor.AnnularFacePassages.lower_four_injective,
    ``FourColor.DiskBoundaryInteriorInterval.ordered,
    ``FourColor.DiskBoundaryAlternatingException.zero_star,
    ``FourColor.DiskBoundaryAlternatingException.independent,
    ``FourColor.FiveRimLowerFourAnnulus.boundary_ne_rim,
    ``FourColor.FiveRimLowerFourAnnulus.boundary_injective,
    ``FourColor.FiveRimLowerFourReturns.vertices,
    ``FourColor.FiveRimLowerFourReturns.rim_incidence,
    ``FourColor.FiveRimLowerFourReturns.advance,
    ``FourColor.FiveRimLowerFourReturns.returns,
    ``FourColor.FiveRimLowerFourGeometry.cap,
    ``FourColor.FiveRimLowerFourGeometry.port_degree,
    ``FourColor.FiveRimLowOuterWheel.independent,
    ``FourColor.FiveRimLowOuterWheel.occurrence,
    ``FourColor.FiveRimLowOuterWheel.free_card,
    ``FourColor.FiveRimLowOuterWheel.shared_free,
    ``FourColor.FiveRimLowOuterWheel.strict_retained_darts,
    ``FourColor.FiveRimLowOuterWheel.reconstruct,
    ``FourColor.FiveRimLowOuterBoundary.connected,
    ``FourColor.MatchedWheelAbsorbedRemote.quotient_minimum,
    ``FourColor.MatchedWheelAbsorbedRemote.native_minimum,
    ``FourColor.EvenCoreOddBudget.supplied,
    ``FourColor.FiveRimLowerFourRim.supplied,
    ``FourColor.FiveRimAnnulusRecenter.boundary_zero,
    ``FourColor.LowOuterWheelSupply.outer_occurrence,
    ``FourColor.TwoTipTipCapProfile.boundary_degrees,
    ``FourColor.TwoTipTipCapProfile.ordinary,
    ``FourColor.TwoTipTipCapProfile.active_neighbour,
    ``FourColor.TwoTipTipCapProfile.hub_neighbours,
    ``FourColor.NativeEvenHubContinuation.graph_degree,
    ``FourColor.NativeEvenHubContinuation.graph_size,
    ``FourColor.TwoTipLongTipContinuation.fringe,
    ``FourColor.TwoTipLongTipContinuation.ordinary,
    ``FourColor.TwoTipLongTipContinuation.hub_degree,
    ``FourColor.TwoTipLongTipContinuation.extra_two_away,
    ``FourColor.TwoTipLongTipContinuation.graph_darts,
    ``FourColor.TwoTipLongTipContinuation.parent_size]
  let decisions := [``FourColor.TwoTipTipCapDecision.colourable_or_long_three,
    ``FourColor.TwoTipTipCapDecision.shore_or_long_three]
  let conditional := [``FourColor.FiveRimLowOuterContinuation.colourable,
    ``FourColor.LowOuterWheelSupply.colourable,
    ``FourColor.NativeEvenHubContinuation.four_colourable,
    ``FourColor.NativeEvenHubContinuation.five_colourable,
    ``FourColor.TwoTipLongTipContinuation.four_colourable,
    ``FourColor.TwoTipLongTipContinuation.five_colourable] ++ decisions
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
  let recursive := [`FourColor.NativeTwoSeamContinuation.Smaller,
    `FourColor.NativeSourceReturnFrontier.SourceSmaller]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut all : NameSet := {}
  for root in constructive ++ conditional do
    unless env.contains root do throwError m!"Missing low outer wheel root: {root}"
    let mut todo := [root]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let name := todo.head!
      todo := todo.tail!
      if !seen.contains name then
        seen := seen.insert name
        all := all.insert name
        if forbidden.any (·.isPrefixOf name) then
          throwError m!"Forbidden low outer wheel dependency in {root}: {name}"
        if !conditional.contains root && recursive.any (·.isPrefixOf name) then
          throwError m!"Geometric parity selection assumes recursive colouring: {root}, {name}"
        if !decisions.contains root &&
            (`FourColor.NativeSourceReturnFrontier.SourceSmaller).isPrefixOf name then
          throwError m!"The low outer wheel must not require source return: {root}"
        if let some declaration := env.find? name then
          todo := declaration.getUsedConstantsAsSet.toList ++ todo
    if root == ``FourColor.FiveRimLowOuterWheel.occurrence then
      for required in [``FourColor.DiskBoundaryAlternatingException.independent,
          ``FourColor.FiveRimLowerFourGeometry.cap,
          ``FourColor.FiveRimLowerFourAnnulus.boundary_injective] do
        unless seen.contains required do
          throwError m!"Missing actual geometric hat supply: {required}"
    if root == ``FourColor.FiveRimLowOuterContinuation.colourable then
      for required in [``FourColor.MatchedWheelFacialNormalization.supplied,
          ``FourColor.FiveRimLowOuterBoundary.connected,
          ``FourColor.MatchedWheelAbsorbedRemote.native_minimum,
          ``FourColor.EvenCoreOddBudget.supplied,
          ``FourColor.MatchedWheelOddBudget.joint_budget,
          ``FourColor.NativeSimpleNormalization.normalize,
          ``FourColor.JointWheelReconstruction.reconstruct] do
        unless seen.contains required do
          throwError m!"Missing strict compatible wheel reconstruction: {required}"
    if root == ``FourColor.LowOuterWheelSupply.colourable then
      for required in [``FourColor.LowOuterWheelSupply.outer_occurrence,
          ``FourColor.FiveRimAnnulusRecenter.boundary_zero,
          ``FourColor.FiveRimLowerFourRim.supplied,
          ``FourColor.FiveRimLowOuterContinuation.colourable] do
        unless seen.contains required do
          throwError m!"Missing geometric parity selection: {required}"
    if root == ``FourColor.TwoTipLongTipContinuation.four_colourable then
      for required in [``FourColor.TwoTipTipCapProfile.hub_neighbours,
          ``FourColor.TwoTipTipCapProfile.ordinary,
          ``FourColor.TwoTipTipCapContinuation.strict_darts,
          ``FourColor.NativeEvenHubContinuation.four_colourable,
          ``FourColor.LowOuterWheelSupply.colourable] do
        unless seen.contains required do
          throwError m!"Missing actual long cap consumer: {required}"
    if conditional.contains root &&
        !seen.contains `FourColor.NativeTwoSeamContinuation.Smaller then
      throwError m!"Missing explicit strict native induction in {root}"
    if decisions.contains root &&
        !seen.contains `FourColor.NativeSourceReturnFrontier.SourceSmaller then
      throwError m!"Missing explicit source induction at the short-cap alternative: {root}"
    if root == ``FourColor.TwoTipTipCapDecision.shore_or_long_three then
      unless seen.contains ``FourColor.FourCycleOrderedFillings.diagonal13 do
        throwError "Missing the original complete shore colouring and tip inequality"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected low outer wheel axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Low outer wheel: {constructive.length} independent structural roots and \
    {conditional.length} explicit conditional colouring roots; {all.toList.length} \
    declarations, standard axioms only. Geometry supplies the parity through a \
    four-star, a connected planar quotient, shared reconstruction and actual dart \
    descent. Actual long caps with outer degree four or five close continuation. \
    The remaining repeated-extra tip cap has hub eight and extra three; universal \
    ordered disk compatibility, both induction discharges and full coverage remain open."
