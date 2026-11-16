import MettapediaFourColor.OriginalWheelNativeCoreEntry
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.NativeNormalizedLabels.vertices,
    ``FourColor.NativeNormalizedLabels.vertex_value,
    ``FourColor.NativeNormalizedLabels.adjacency,
    ``FourColor.NativeNormalizedLabels.graphIso,
    ``FourColor.NativeProjectionDegree.degree_le,
    ``FourColor.NativeWheelCurvature.projected_upper,
    ``FourColor.NativeWheelCurvature.simple_lower,
    ``FourColor.NativeWheelCurvature.upper,
    ``FourColor.NativeWheelCurvature.remote_exact,
    ``FourColor.NativeWheelCurvature.remote_image,
    ``FourColor.NativeWheelCurvature.remote_fives,
    ``FourColor.NativeWheelCurvature.frame,
    ``FourColor.OriginalWheelNativeCoreEntry.supplied,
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
    if root == ``FourColor.NativeWheelCurvature.remote_exact then
      for required in [``FourColor.NativeNormalizedLabels.graphIso,
        ``FourColor.NativeProjectionDegree.degree_le,
        ``FourColor.NativeCoreCurvature.neighbours_le_degree,
        ``FourColor.CoreWheelRemote.degree] do
        unless seen.contains required do
          throwError m!"Missing exact native/quotient degree comparison: {required}"
    if root == ``FourColor.NativeWheelCurvature.frame then
      for required in [``FourColor.NativeWheelCurvature.upper,
        ``FourColor.NativeWheelCurvature.remote_exact,
        ``FourColor.NativeWheelCurvature.remote_fives,
        ``FourColor.CoreWheelRemote.original_sphere,
        ``FourColor.SphericalSixStarSupply.defects_twelve] do
        unless seen.contains required do
          throwError m!"Missing native degree or original curvature transport: {required}"
    if root == ``FourColor.OriginalWheelNativeCoreEntry.supplied then
      for required in [``FourColor.OriginalWheelLowEntry.supplied,
        ``FourColor.CoreWheelLowNormalization.supplied_low,
        ``FourColor.PrescribedDigonNormalization.after_pair,
        ``FourColor.NativeWheelCurvature.frame,
        ``FourColor.OriginalWheelSupply.geometry,
        ``FourColor.OriginalWheelNativeSphere.geometry,
        ``FourColor.OriginalWheelNativeSphere.strict_darts] do
        unless seen.contains required do
          throwError m!"Missing original supply, actual native frame or strict sphere: {required}"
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
  logInfo m!"Native core entry: {roots.length} roots; {all.toList.length} declarations. \
    Standard axioms only. Original five/six sources above seventy-two vertices \
    supply a strict native spherical low-fringe entry with upper degree six, \
    remote minimum five and at most twelve remote fives, or are independently \
    coloured. Complete smaller colourings reconstruct. Universal move selection, \
    degree-three continuation and terminal coverage remain open."
