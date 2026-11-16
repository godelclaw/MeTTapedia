import MettapediaFourColor.NativeFivePortSourceColouring
import MettapediaFourColor.NativeFiveSixColouringAlternative
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.TwoPortCutMove.boundary_card,
    ``FourColor.TwoPortCutMove.removed_card,
    ``FourColor.NativeAlternatingPorts.nonadjacent,
    ``FourColor.NativeAlternatingPorts.alternating,
    ``FourColor.FivePortLayerGrowth.growth,
    ``FourColor.FivePortArbitraryOrder.transport,
    ``FourColor.FivePortArbitraryOrder.cardinality_eq,
    ``FourColor.FivePortGrowthConsumer.supports_reach,
    ``FourColor.FivePortGrowthConsumer.growth,
    ``FourColor.NativeFivePortGrowth.step,
    ``FourColor.FiveCycleCapRealization.Realization.primary,
    ``FourColor.FiveCycleCapRealization.Realization.cardinality,
    ``FourColor.FiveCycleCapGeometry.Geometry.realization,
    ``FourColor.NativePentagonBoundary.length_five,
    ``FourColor.NativePentagonBoundary.vertices_bijective,
    ``FourColor.NativePentagonBoundary.portBase_bijective,
    ``FourColor.NativePentagonSupport.terminal,
    ``FourColor.NativeFivePortShoreSupport.enough,
    ``FourColor.NativeFivePortShoreSupport.nonterminal,
    ``FourColor.CompleteShoreGluing.glue,
    ``FourColor.NativeFivePortSourceColouring.tait_of_cut,
    ``FourColor.NativeFivePortSourceColouring.original_colourable,
    ``FourColor.NativeFivePortSourceColouring.colourable_of_cut,
    ``FourColor.NativeFivePortSourceColouring.colourable_of_unfilled,
    ``FourColor.NativeFiveSixColouringAlternative.colourable_or_filled,
    ``FourColor.NativeFiveSixColouringAlternative.alternative]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.Bulk,
    `FourColor.Present, `FourColor.Configurations,
    `FourColor.theConfig, `FourColor.theRedpart, `FourColor.Discharge,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.TriangleChainComplete,
    `FourColor.P2Replay62, `FourColor.WheelComplete,
    `FourColor.DiamondProfileData, `FourColor.WheelRepairData,
    `FourColor.ExceptionalRepairData, `FourColor.NativePentacapReduction,
    `FourColor.check_reducible_valid, `FourColor.check_reducible_valid_num,
    `FourColor.check_reducible_valid_at,
    `FourColor.Hypermap.MinimalCounterExample, `FourColor.MinimalExceptionalEmbedding,
    `FourColor.ReferenceEvenWheelExclusion, `FourColor.ReferenceSixStarSupply,
    `Mettapedia.GraphTheory.FourColor.L0TwoFaceMinimumRepair,
    `Mettapedia.GraphTheory.FourColor.L0NativeTwoFaceRepair,
    (Name.str `Mettapedia.GraphTheory.FourColor.GoertzelV24TwoEdgeCutMinimality
      "GraphBackedVertexMinimalTaitCounterexample")]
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
    if root == ``FourColor.NativeFivePortSourceColouring.tait_of_cut then
      for required in [``FourColor.TwoPortCutMove.boundary_card,
        ``FourColor.ExactFiveTerminalPeeling.reaches_five,
        ``FourColor.NativeAlternatingPorts.alternating,
        ``FourColor.FivePortLayerGrowth.growth,
        ``FourColor.FivePortArbitraryOrder.supported,
        ``FourColor.NativeFivePortSlab.slab,
        ``FourColor.NativeFivePortSlab.recovered_side,
        ``FourColor.NativeFivePortGrowth.step,
        ``FourColor.FiveCycleCapGeometry.Geometry.realization,
        ``FourColor.FiveCycleCapRealization.Realization.primary,
        ``FourColor.NativePentagonSupport.terminal,
        ``FourColor.NativeFivePortShoreSupport.enough,
        ``FourColor.NativeFivePortShoreSupport.nonterminal,
        ``FourColor.CompleteShoreGluing.glue,
        ``Mettapedia.GraphTheory.FourColor.CycleCap.coloringOf_isTait] do
        unless seen.contains required do
          throwError m!"Missing actual source witness dependency: {required}"
    if root == ``FourColor.NativeFiveSixColouringAlternative.alternative then
      for required in [``FourColor.NativeFivePortSourceColouring.colourable_of_unfilled,
        ``FourColor.OriginalWheelSupply.strict_reduction] do
        unless seen.contains required do
          throwError m!"Missing solved-or-strict-reduction source dependency: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Native five-port source: {roots.length} roots; {all.toList.length} declarations. \
    Standard axioms only. Actual terminals, full shore induction, literal seam gluing \
    and original four-colouring reconstruction are consumed. Wheel-output closure, \
    at-most72 terminals and higher-degree coverage remain separate."
