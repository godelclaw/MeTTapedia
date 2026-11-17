import MettapediaFourColor.NativePaidThreeSupply
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.NativeThreeStar.neighbour_injective,
    ``FourColor.NativeThreeStar.keep_rim,
    ``FourColor.NativeThreeStar.removed_card,
    ``FourColor.NativeThreeStar.retained_vertex_iff,
    ``FourColor.NativeThreeStar.induced_adjacency,
    ``FourColor.NativeThreeStar.native_face_rim,
    ``FourColor.NativeThreeStar.face_cube,
    ``FourColor.NativeThreeStar.vertex_count,
    ``FourColor.NativeThreeStar.dart_count,
    ``FourColor.NativeThreeStar.strict_darts,
    ``FourColor.NativeThreeStar.connected_reduced,
    ``FourColor.NativeThreeStar.sphere_reduced,
    ``FourColor.NativeThreeStar.removed_at,
    ``FourColor.NativeThreeStar.degree_loss,
    ``FourColor.NativeThreeStar.neighbour_degree,
    ``FourColor.NativeThreeStar.reconstruct,
    ``FourColor.NativeThreeStar.reduction,
    ``FourColor.NativeCoreThreeStar.upper,
    ``FourColor.NativeCoreThreeStar.remote_degree,
    ``FourColor.NativeCoreThreeStar.remote_minimum,
    ``FourColor.NativeCoreThreeStar.remote_fives,
    ``FourColor.NativeCoreThreeStar.minimum_two,
    ``FourColor.NativeCoreThreeStar.preserves,
    ``FourColor.NativePaidThreeReduction.neighbour_becomes_even,
    ``FourColor.NativePaidThreeReduction.paid_budget,
    ``FourColor.NativePaidThreeReduction.supplied_low,
    ``FourColor.NativePaidThreeReduction.reduction,
    ``FourColor.NativePaidThreeSupply.supplied_star,
    ``FourColor.NativePaidThreeSupply.supplied_reduction]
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
    if root == ``FourColor.NativeThreeStar.sphere_reduced then
      for required in [``FourColor.NativeThreeStar.face_cube,
        ``FourColor.NativeThreeStar.connected_reduced,
        ``FourColor.NativeThreeStar.vertex_count,
        ``FourColor.NativeThreeStar.dart_count,
        ``FourColor.EulerianDartDeletion.cyclic] do
        unless seen.contains required do
          throwError m!"Missing literal native sphere obligation: {required}"
    if root == ``FourColor.NativeThreeStar.reconstruct then
      for required in [``FourColor.NativeThreeStar.induced_adjacency,
        ``FourColor.NativeThreeStar.hub_dart,
        ``FourColor.FourFoldFourColouring.unused] do
        unless seen.contains required do
          throwError m!"Missing complete-colouring reconstruction: {required}"
    if root == ``FourColor.NativePaidThreeReduction.paid_budget then
      unless seen.contains ``FourColor.NativeThreeStar.degree_loss do
        throwError "Paid odd budget must use actual native degree loss"
    if root == ``FourColor.NativePaidThreeSupply.supplied_reduction then
      for required in [``FourColor.NativeThreeFringeSupply.packing,
        ``FourColor.NativeThreeFringeSupply.curvature_balance,
        ``FourColor.NativePaidThreeSupply.supplied_star,
        ``FourColor.NativePaidThreeReduction.reduction,
        ``FourColor.NativeThreeStar.sphere_reduced,
        ``FourColor.NativeThreeStar.reconstruct,
        ``FourColor.NativeCoreThreeStar.minimum_two] do
        unless seen.contains required do
          throwError m!"Missing supplied native paid reduction: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Native paid three-star: {roots.length} roots; {all.toList.length} declarations. \
    Standard axioms only. Actual three-deletion preserves the native sphere, \
    loses six darts and reconstructs every whole smaller colouring. An odd \
    noncore neighbour pays a strict total-odd drop and supplies another low \
    fringe. Geometry supplies that branch under five TOTAL odd vertices, \
    not from the original twelve-REMOTE-five entry. Larger-budget supply, \
    blocked core folds, joint-ear supply and universal terminals remain open."
