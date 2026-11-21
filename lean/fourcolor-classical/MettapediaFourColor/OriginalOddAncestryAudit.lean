import MettapediaFourColor.OriginalOddAncestry
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.OriginalOddAncestry.Data.saturated_image,
    ``FourColor.OriginalOddAncestry.Data.saturated_flat,
    ``FourColor.OriginalOddAncestry.Data.fourStep,
    ``FourColor.OriginalOddAncestry.Data.twoStep,
    ``FourColor.OriginalOddAncestry.Data.four_original_budget,
    ``FourColor.OriginalOddAncestry.Data.no_three_preservation,
    ``FourColor.OriginalWheelOddAncestry.data,
    ``FourColor.OriginalWheelOddAncestry.unseen_iff_cluster,
    ``FourColor.OriginalWheelOddAncestry.saturated_cluster_flat,
    ``FourColor.OriginalWheelOddAncestry.saturated_source_commute]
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
    if root == ``FourColor.OriginalWheelOddAncestry.saturated_cluster_flat then
      for required in [``FourColor.OriginalOddAncestry.Data.saturated_flat,
        ``FourColor.OriginalWheelOddAncestry.unseen_iff_cluster,
        ``FourColor.CoreWheelFacialParity.degree_parity,
        ``FourColor.CoreWheelFacialParity.original_injective,
        ``FourColor.SphericalSixStarSupply.defects_twelve] do
        unless seen.contains required do
          throwError m!"Missing actual source ancestry: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Original odd ancestry: {roots.length} roots; {all.toList.length} declarations. \
    Standard axioms only. Actual wheel saturation forces a flat absorbed \
    source cluster. Legal four-folds and degree-two deletions retain original \
    parity. Isolated three-star deletion requires new accounting. Global \
    development, contact exits and universal induction remain open."
