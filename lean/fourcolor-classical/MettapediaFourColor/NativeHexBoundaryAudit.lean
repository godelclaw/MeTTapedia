import MettapediaFourColor.NativeHexBoundary
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.HexCellVariation.variation_add,
    ``FourColor.HexCellVariation.signed_occurrences,
    ``FourColor.HexCellVariation.difference_nonzero,
    ``FourColor.HexCellVariation.seed_boundary,
    ``FourColor.HexCellVariation.edges_variation,
    ``FourColor.HexCellVariation.boundary_le_occurrences,
    ``FourColor.NativeHexBoundary.core_lower,
    ``FourColor.NativeHexBoundary.not_sparse]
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
    if root == ``FourColor.NativeHexBoundary.not_sparse then
      for required in [``FourColor.HexCellVariation.seed_boundary,
        ``FourColor.HexCellVariation.signed_occurrences,
        ``FourColor.HexCellVariation.edges_variation,
        ``FourColor.NativeSparseSaturatedFrontier.remaining_cases,
        ``FourColor.EulerianSphere.degree] do
        unless seen.contains required do
          throwError m!"Missing boundary or actual native count: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Hex boundary: {roots.length} roots; {all.toList.length} declarations. \
    Standard axioms only. A complete signed cell-chain reading on actual core \
    darts excludes the sparse saturated frontier. Supplying and preserving \
    that reading, geometric exits, recursive induction discharge and original \
    small bases remain open."
