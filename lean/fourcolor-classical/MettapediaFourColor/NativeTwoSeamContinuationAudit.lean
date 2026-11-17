import MettapediaFourColor.NativeTwoSeamContinuation
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [
    ``FourColor.NativeRotationFacialNormalization.label_constant,
    ``FourColor.NativeRotationFacialNormalization.faithful,
    ``FourColor.NativeRotationFacialNormalization.loopless,
    ``FourColor.NativeRotationFacialNormalization.connected,
    ``FourColor.NativeRotationFacialNormalization.normalize,
    ``FourColor.NativeRotationFacialNormalization.labels,
    ``FourColor.NativeRotationFacialNormalization.adjacency,
    ``FourColor.NativeRotationFacialNormalization.degree_count,
    ``FourColor.NativeRotationFacialNormalization.reconstruct,
    ``FourColor.NativeTwoSeamTriangleCounts.three_iff,
    ``FourColor.NativeTwoSeamTriangleCounts.labelled_count,
    ``FourColor.NativeTwoSeamTriangleCounts.off_boundary,
    ``FourColor.NativeTwoSeamTriangleCounts.spoke_sides,
    ``FourColor.NativeTwoSeamTriangleCounts.hub,
    ``FourColor.NativeTwoSeamNormalization.raw_cyclic,
    ``FourColor.NativeTwoSeamNormalization.shore_split,
    ``FourColor.NativeTwoSeamNormalization.normalize,
    ``FourColor.NativeTwoSeamNormalization.rawLabels,
    ``FourColor.NativeTwoSeamNormalization.labels_injective,
    ``FourColor.NativeTwoSeamNormalization.raw_adjacency,
    ``FourColor.NativeTwoSeamNormalization.adjacency,
    ``FourColor.NativeTwoSeamNormalization.degree_count,
    ``FourColor.NativeTwoSeamNormalization.hub_two,
    ``FourColor.NativeTwoSeamNormalization.degree_unchanged,
    ``FourColor.NativeTwoSeamNormalization.strict_darts,
    ``FourColor.NativeTwoSeamBudget.original_away,
    ``FourColor.NativeTwoSeamBudget.off_seam,
    ``FourColor.NativeTwoSeamBudget.hub_edge,
    ``FourColor.NativeTwoSeamBudget.upper,
    ``FourColor.NativeTwoSeamBudget.remote_minimum,
    ``FourColor.NativeTwoSeamBudget.odd_budget,
    ``FourColor.NativeTwoSeamBudget.low,
    ``FourColor.NativeTwoSeamBudget.frame,
    ``FourColor.NativeTwoSeamBudget.normalized_continuation,
    ``FourColor.NativeTwoSeamContinuation.raw_colour,
    ``FourColor.NativeTwoSeamContinuation.shore_colour,
    ``FourColor.NativeTwoSeamContinuation.colourable_of_smaller]
  let forbidden := [`sorryAx, `Lean.ofReduceBool,
    `FourColor.NativeCoreCurvature.supplied_low,
    `FourColor.CoreFringeCurvature.supplied_low,
    `FourColor.CoreFringeCurvature.spherical_supplier,
    `FourColor.Bulk, `FourColor.Present, `FourColor.Configurations,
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
    if root == ``FourColor.NativeTwoSeamContinuation.colourable_of_smaller then
      for required in [``FourColor.NativeRepeatedCoreSplit.supplied,
        ``FourColor.NativeRotationFacialNormalization.normalize,
        ``FourColor.SourceConstruction.sourceMap_planar_of_vertexCovered,
        ``FourColor.NativeFacialNormalization.normalize,
        ``FourColor.NativeTwoSeamTriangleCounts.hub,
        ``FourColor.NativeTwoSeamNormalization.degree_unchanged,
        ``FourColor.NativeTwoSeamNormalization.strict_darts,
        ``FourColor.NativeTwoSeamBudget.odd_budget,
        ``FourColor.NativeTwoNormalization.normalize,
        ``FourColor.NativeTwoCoreRebase.odd_budget,
        ``FourColor.NativeRotationFacialNormalization.reconstruct,
        ``FourColor.CliqueSeparatorColouring.align,
        ``FourColor.CliqueSeparatorColouring.reconstruct] do
        unless seen.contains required do
          throwError m!"Missing native two-shore continuation: {required}"
    if root == ``FourColor.NativeTwoSeamBudget.odd_budget then
      for required in [``FourColor.NativeTwoSeamNormalization.hub_two,
        ``FourColor.NativeTwoSeamNormalization.degree_count,
        ``FourColor.NativeFacialDegree.degree_count,
        ``FourColor.NativeTwoSeamTriangleCounts.three_iff,
        ``FourColor.NativeTwoSeamTriangleCounts.off_boundary,
        ``FourColor.NativeTwoSeamNormalization.labels_injective] do
        unless seen.contains required do
          throwError m!"Missing exact native child budget: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Native two-seam continuation: {roots.length} roots; \
    {all.toList.length} declarations. Standard axioms only. Both normalized \
    children retain the curvature frame and odd budget, the seam hub has \
    degree two, and cleanup returns minimum-three strict smaller problems. \
    Complete colourings reconstruct jointly. This closes the repeated-core \
    case of strict induction; other blocked folds, low-core stalls, original \
    small-source terminals and universal coverage remain open."
