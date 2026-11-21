import MettapediaFourColor.LocalMatchedWheelContinuation
import MettapediaFourColor.MatchedWheelClosedColouring
import Lean.Util.CollectAxioms

/-! Audit of exact overlap accounting and complete matched-wheel consumers. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.MatchedWheelDigonUnion.incidence,
    ``FourColor.MatchedWheelDigonUnion.even_of_disjoint,
    ``FourColor.MatchedWheelCollisionBudget.degree_parity,
    ``FourColor.MatchedWheelCollisionBudget.joint_budget,
    ``FourColor.MatchedWheelOwnedFrees.collision_count,
    ``FourColor.MatchedWheelOddPetals.cluster_credit,
    ``FourColor.MatchedWheelClosedColouring.colourable,
    ``FourColor.LocalMatchedWheelContinuation.supplied]
  let forbidden := [`sorryAx, `Lean.ofReduceBool,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.TriangleChainComplete,
    `FourColor.Bulk, `FourColor.Present, `FourColor.Configurations,
    `FourColor.theConfig, `FourColor.theRedpart, `FourColor.Discharge,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `FourColor.P2Replay62, `FourColor.Hypermap.MinimalCounterExample,
    `FourColor.ReferenceEvenWheelExclusion, `FourColor.ReferenceSixStarSupply,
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
        if root == ``FourColor.MatchedWheelClosedColouring.colourable &&
            name == ``FourColor.NativeTwoSeamContinuation.Smaller then
          throwError m!"Closed consumer retained a strict induction assumption: {name}"
        if let some info := env.find? name then
          todo := info.getUsedConstantsAsSet.toList ++ todo
    if root == ``FourColor.MatchedWheelClosedColouring.colourable then
      for required in [``FourColor.MatchedWheelDigonUnion.incidence,
          ``FourColor.MatchedWheelCollisionBudget.joint_budget,
          ``FourColor.NativeSevenOdd.colourable,
          ``FourColor.MatchedWheelFacialNormalization.reconstruct] do
        unless seen.contains required do
          throwError m!"Missing closed reconstruction obligation: {required}"
    if root == ``FourColor.LocalMatchedWheelContinuation.supplied then
      for required in [``FourColor.MatchedWheelOwnedFrees.collision_count,
          ``FourColor.MatchedWheelOddPetals.cluster_credit,
          ``FourColor.LocalWheelOpenBoundary.occurrence_boundary,
          ``FourColor.MatchedWheelFacialNormalization.strict_darts,
          ``FourColor.MatchedWheelFacialNormalization.reconstruct] do
        unless seen.contains required do
          throwError m!"Missing actual mixed-wheel obligation: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Matched wheel overlaps: {roots.length} roots; {all.toList.length} declarations. \
    Standard axioms only. Actual paired ports pay for parity changes. \
    The seven-odd consumer is closed; the twelve-odd continuation retains \
    its stated strict native induction hypothesis. Universal mixed-wheel \
    supply and original five/six induction remain open."

#check FourColor.MatchedWheelClosedColouring.colourable
#check FourColor.LocalMatchedWheelContinuation.supplied
