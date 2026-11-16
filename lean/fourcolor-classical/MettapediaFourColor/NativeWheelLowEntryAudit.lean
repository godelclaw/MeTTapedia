import MettapediaFourColor.OriginalWheelLowEntry
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.PrescribedDigonNormalization.prepend,
    ``FourColor.PrescribedDigonNormalization.after_edge,
    ``FourColor.PrescribedDigonNormalization.after_pair,
    ``FourColor.NativeProjectionDegree.two_missing,
    ``FourColor.CoreWheelLowNormalization.source_pair,
    ``FourColor.CoreWheelLowNormalization.prescribed,
    ``FourColor.CoreWheelLowNormalization.native_degree,
    ``FourColor.CoreWheelLowNormalization.supplied_low,
    ``FourColor.OriginalWheelLowEntry.supplied,
    ``FourColor.OriginalWheelNativeSphere.reconstruct]
  let forbidden := [`FourColor.NativeCoreCurvature.supplied_low,
    `FourColor.CoreFringeCurvature.supplied_low,
    `FourColor.CoreFringeCurvature.spherical_supplier,
    `sorryAx, `Lean.ofReduceBool, `FourColor.Bulk,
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
    if root == ``FourColor.PrescribedDigonNormalization.after_pair then
      for required in [``FourColor.AdjacentDigonSuppression.next_returns,
        ``FourColor.LabelledDigonConnectivity.single_edge_colourable,
        ``FourColor.PrescribedDigonNormalization.after_edge,
        ``FourColor.NativeDigonNormalization.normalize] do
        unless seen.contains required do
          throwError m!"Missing prescribed deletions, terminal or normalization: {required}"
    if root == ``FourColor.CoreWheelLowNormalization.native_degree then
      for required in [``FourColor.NativeProjectionDegree.two_missing,
        ``FourColor.CoreWheelLowNormalization.source_pair,
        ``FourColor.NativeTriangularRealization.node_projection,
        ``FourColor.CoreRemoteQuotient.singleton] do
        unless seen.contains required do
          throwError m!"Missing actual native-star injection or source interpretation: {required}"
    if root == ``FourColor.OriginalWheelLowEntry.supplied then
      for required in [``FourColor.CoreWheelLowNormalization.supplied_low,
        ``FourColor.CoreWheelLowNormalization.native_degree,
        ``FourColor.PrescribedDigonNormalization.after_pair,
        ``FourColor.CoreWheelAdjacentDigons.opposite_returns,
        ``FourColor.SphericalSixStarSupply.supply_of_twelve,
        ``FourColor.OriginalWheelSupply.geometry,
        ``FourColor.OriginalWheelNativeSphere.geometry,
        ``FourColor.OriginalWheelNativeSphere.strict_darts] do
        unless seen.contains required do
          throwError m!"Missing geometric source supply, native degree or strict sphere: {required}"
    if root == ``FourColor.OriginalWheelNativeSphere.reconstruct then
      for required in [``FourColor.NativeTriangularRealization.graph_colouring,
        ``FourColor.NativeDigonNormalization.reconstruct,
        ``FourColor.JointWheelReconstruction.reconstruct,
        ``FourColor.JointWheelReconstruction.reconstruct_unchanged] do
        unless seen.contains required do
          throwError m!"Missing complete shared native colouring: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Low native wheel entry: {roots.length} roots; {all.toList.length} declarations. \
    Standard axioms only. Original five/six spheres above seventy-two vertices \
    supply a strict native triangular sphere with an actual core-adjacent vertex \
    of degree at most four, or are independently coloured. Both prescribed missing \
    source incidences survive normalization. Complete smaller colourings reconstruct. \
    Native curvature transport, continuation and terminal coverage remain open."
