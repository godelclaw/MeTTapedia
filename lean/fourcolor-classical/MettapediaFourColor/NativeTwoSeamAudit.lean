import MettapediaFourColor.NativeTwoSeamCapFaces
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [
    ``FourColor.NativeParallelFaceCut.two_sided,
    ``FourColor.NativeParallelFaceCut.exists_cut,
    ``FourColor.NativeFaceShores.constant,
    ``FourColor.NativeFaceShores.intersection,
    ``FourColor.NativeFaceShores.no_cross,
    ``FourColor.NativeFaceShores.proper_split,
    ``FourColor.NativeRepeatedCoreSplit.spoke_edge_injective,
    ``FourColor.NativeRepeatedCoreSplit.cut_width,
    ``FourColor.NativeRepeatedCoreSplit.rim_sides,
    ``FourColor.NativeRepeatedCoreSplit.supplied,
    ``FourColor.NativeInducedShore.returnCode_subtype,
    ``FourColor.NativeInducedShore.graphIso,
    ``FourColor.NativeInducedShore.euler,
    ``FourColor.NativeInducedShore.strict_darts,
    ``FourColor.NativeInducedShore.degree_unchanged,
    ``FourColor.NativeTwoSeamShores.full_interior,
    ``FourColor.NativeTwoSeamShores.connected,
    ``FourColor.NativeTwoSeamShores.euler,
    ``FourColor.NativeTwoSeamShores.strict_darts,
    ``FourColor.NativeTwoSeamShores.degree_unchanged,
    ``FourColor.NativeTwoSeamShores.reconstruct,
    ``FourColor.NativeTwoSeamReduction.supplied,
    ``FourColor.NativeTwoSeamFaces.facial_eq,
    ``FourColor.NativeTwoSeamFaces.facial_step,
    ``FourColor.NativeTwoSeamFaces.opposite_is_seam,
    ``FourColor.NativeTwoSeamCapFaces.opposite_card,
    ``FourColor.NativeTwoSeamCapFaces.true_period,
    ``FourColor.NativeTwoSeamCapFaces.opposite_period,
    ``FourColor.NativeTwoSeamCapFaces.two_or_three]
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
    if root == ``FourColor.NativeTwoSeamReduction.supplied then
      for required in [``FourColor.NativeParallelFaceCut.exists_cut,
        ``FourColor.NativeRepeatedCoreSplit.rim_sides,
        ``FourColor.NativeFaceShores.constant,
        ``FourColor.NativeInducedShore.returnCode_subtype,
        ``FourColor.NativeInducedShore.graphIso,
        ``FourColor.NativeInducedShore.euler,
        ``FourColor.NativeInducedShore.strict_darts,
        ``FourColor.CliqueShoreGeometry.connected_left,
        ``FourColor.CliqueSeparatorColouring.align,
        ``FourColor.NativeTwoSeamShores.reconstruct] do
        unless seen.contains required do
          throwError m!"Missing actual native shore supplier: {required}"
    if root == ``FourColor.NativeTwoSeamCapFaces.two_or_three then
      for required in [``FourColor.NativeTwoSeamCapFaces.opposite_card,
        ``FourColor.NativeTwoSeamFaces.opposite_is_seam,
        ``FourColor.NativeTwoSeamFaces.facial_step,
        ``FourColor.NativeRepeatedCoreSplit.cut_width,
        ``FourColor.EulerianDartGeometry.triangular] do
        unless seen.contains required do
          throwError m!"Missing exact native cap-face proof: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Native two-seam geometry: {roots.length} roots; \
    {all.toList.length} declarations. Standard axioms only. Geometry supplies \
    proper connected shore maps with strict actual dart descent, inherited \
    spherical Euler equality and complete shared colouring reconstruction. \
    Only the seam endpoints change degree; the cap has two opposite-side \
    darts, while retained original faces remain triangles. Normalized child \
    odd budgets, the continuing induction and universal coverage remain open."
