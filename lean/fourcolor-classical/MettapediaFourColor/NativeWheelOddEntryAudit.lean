import MettapediaFourColor.OriginalWheelFacialEntry
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.NativeFacialNormalization.faceImage_label,
    ``FourColor.NativeFacialNormalization.prepend,
    ``FourColor.NativeFacialNormalization.normalize,
    ``FourColor.NativeFacialNormalization.projected_triangle,
    ``FourColor.NativeFacialNormalization.labelled_triangle_count,
    ``FourColor.NativeFacialDegree.degree_count,
    ``FourColor.CoreWheelFacialNormalization.supplied,
    ``FourColor.CoreWheelFacialNormalization.native_degree,
    ``FourColor.CoreWheelDigonClassification.middle_joined,
    ``FourColor.CoreWheelDigonClassification.free_of_petal,
    ``FourColor.CoreWheelDigonClassification.outside_digon,
    ``FourColor.CoreWheelFacialCounts.free_injective,
    ``FourColor.CoreWheelFacialCounts.free_digons,
    ``FourColor.CoreWheelFacialCounts.free_digon_count,
    ``FourColor.CoreWheelFacialCounts.no_free_digons,
    ``FourColor.CoreWheelFacialCounts.star_count,
    ``FourColor.CoreWheelFacialCounts.partition,
    ``FourColor.CoreWheelFacialParity.degree_loss,
    ``FourColor.CoreWheelFacialParity.degree_parity,
    ``FourColor.CoreWheelFacialParity.original_injective,
    ``FourColor.CoreWheelFacialParity.total_odd,
    ``FourColor.OriginalWheelFacialEntry.original_alternative,
    ``FourColor.OriginalWheelFacialEntry.supplied,
    ``FourColor.OriginalWheelFacialEntry.reconstruct]
  let forbidden := [`FourColor.NativeDigonNormalization.normalize,
    `FourColor.OriginalWheelNormalization.original_alternative,
    `FourColor.NativeCoreCurvature.supplied_low,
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
    if root == ``FourColor.NativeFacialNormalization.normalize then
      for required in [``FourColor.NativeFacialNormalization.prepend,
        ``FourColor.NativeFacialNormalization.faceImage_label,
        ``FourColor.PairedDigonFaces.faceImage_step,
        ``FourColor.PairedDigonFaces.faceImage_surjective,
        ``FourColor.PairedDigonFaces.face_period_iff,
        ``FourColor.PairedDartDeletion.dart_count] do
        unless seen.contains required do
          throwError m!"Missing exact facial normalization: {required}"
    if root == ``FourColor.CoreWheelFacialParity.total_odd then
      for required in [``FourColor.NativeFacialDegree.degree_count,
        ``FourColor.NativeFacialNormalization.labelled_triangle_count,
        ``FourColor.CoreWheelDigonClassification.outside_digon,
        ``FourColor.CoreWheelFacialCounts.free_injective,
        ``FourColor.CoreWheelFacialCounts.free_digon_count,
        ``FourColor.CoreWheelFacialCounts.no_free_digons,
        ``FourColor.CoreWheelFacialCounts.partition,
        ``FourColor.CoreWheelFacialCounts.star_count,
        ``FourColor.CoreWheelFacialParity.degree_parity,
        ``FourColor.SphericalSixStarSupply.defects_twelve] do
        unless seen.contains required do
          throwError m!"Missing original-source odd resource: {required}"
    if root == ``FourColor.OriginalWheelFacialEntry.supplied then
      for required in [``FourColor.NativeFacialNormalization.normalize,
        ``FourColor.OriginalWheelSupply.geometry,
        ``FourColor.CoreWheelFacialParity.total_odd,
        ``FourColor.CoreWheelFacialParity.degree_loss,
        ``FourColor.NativeWheelCurvature.frame,
        ``FourColor.OriginalWheelNativeSphere.geometry,
        ``FourColor.OriginalWheelNativeSphere.strict_darts] do
        unless seen.contains required do
          throwError m!"Missing actual original-source entry: {required}"
    if root == ``FourColor.OriginalWheelFacialEntry.reconstruct then
      for required in [``FourColor.NativeTriangularRealization.graph_colouring,
        ``FourColor.NativeDigonNormalization.reconstruct,
        ``FourColor.JointWheelReconstruction.reconstruct,
        ``FourColor.JointWheelReconstruction.reconstruct_unchanged] do
        unless seen.contains required do
          throwError m!"Missing complete original-source reconstruction: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Original source odd entry: {roots.length} roots; {all.toList.length} declarations. \
    Standard axioms only. Exact facial normalization preserves each noncore \
    original parity; original five/six spheres above seventy-two vertices \
    are independently coloured or supply an actual strict native spherical \
    low-fringe entry with at most twelve TOTAL odd noncore vertices. Full \
    shared colouring reconstruction is retained. General move selection, \
    blocked folds and universal terminal coverage remain open."
