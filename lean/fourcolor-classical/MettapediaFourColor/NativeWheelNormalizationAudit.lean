import MettapediaFourColor.OriginalWheelNativeSphere
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.PairedDigonFaces.faceImage_step,
    ``FourColor.PairedDigonFaces.face_period_iff,
    ``FourColor.PairedDigonFaces.two_or_three,
    ``FourColor.LabelledDigonConnectivity.connected,
    ``FourColor.LabelledDigonConnectivity.single_edge,
    ``FourColor.LabelledDigonConnectivity.single_edge_colourable,
    ``FourColor.NativeDigonNormalization.normalize,
    ``FourColor.NativeDigonNormalization.reconstruct,
    ``FourColor.CoreWheelNormalization.short_faces,
    ``FourColor.CoreWheelNormalization.supplied,
    ``FourColor.CoreWheelNormalization.strict_darts,
    ``FourColor.CoreWheelNormalization.reconstruct,
    ``FourColor.OriginalWheelNormalization.original_alternative,
    ``FourColor.OriginalWheelNormalization.reconstruct,
    ``FourColor.NativeTriangularRealization.geometry,
    ``FourColor.NativeTriangularRealization.edge_projection,
    ``FourColor.NativeTriangularRealization.node_projection,
    ``FourColor.NativeTriangularRealization.graph_colouring,
    ``FourColor.OriginalWheelNativeSphere.supplied,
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
    if root == ``FourColor.NativeDigonNormalization.normalize then
      for required in [``FourColor.PairedDigonFaces.two_or_three,
        ``FourColor.LabelledDigonConnectivity.connected,
        ``FourColor.LabelledDigonConnectivity.single_edge_colourable,
        ``FourColor.PairedDartDeletion.dart_count] do
        unless seen.contains required do
          throwError m!"Missing invariant, independent terminal or strict termination: {required}"
    if root == ``FourColor.OriginalWheelNativeSphere.supplied then
      for required in [``FourColor.OriginalWheelNormalization.original_alternative,
        ``FourColor.OriginalWheelSupply.geometry,
        ``FourColor.SphericalSixStarSupply.supply_of_twelve,
        ``FourColor.CoreWheelNormalization.supplied,
        ``FourColor.NativeDigonNormalization.normalize,
        ``FourColor.NativeTriangularRealization.geometry,
        ``FourColor.ReferenceRotationRealization.euler,
        ``FourColor.EulerianDartGeometry.triangles_of_cube,
        ``FourColor.JointWheelQuotient.strict_darts] do
        unless seen.contains required do
          throwError m!"Missing source supply or literal native sphere geometry: {required}"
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
  logInfo m!"Native wheel normalization: {roots.length} roots; {all.toList.length} declarations. \
    Standard axioms only. Original five/six source geometry supplies a strictly \
    smaller faithful spherical triangular native map or an independently solved \
    branch. Full smaller-map colourings reconstruct the source. Low native degree, \
    continuation, small-source terminals and higher-degree coverage remain open."
