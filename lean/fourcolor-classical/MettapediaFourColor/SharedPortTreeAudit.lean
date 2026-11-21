import MettapediaFourColor.SharedPortTreeAdmitted
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.TreeBoundaryRepair.exists_valid,
    ``FourColor.TreeBoundaryRepair.forced_critical,
    ``FourColor.TreeBoundaryRepair.junction_critical,
    ``FourColor.TreeBoundaryRepair.junction_repair,
    ``FourColor.TreeBoundaryGraph.interpretation,
    ``FourColor.TreeBoundaryGraph.junction_interpretation,
    ``FourColor.JointTreeRepair.Data.strict_darts,
    ``FourColor.JointTreeRepair.reconstruct_of_noCritical,
    ``FourColor.SharedPortTreeGeometry.Post.sphere,
    ``FourColor.SharedPortTreeGeometry.Parent.frame,
    ``FourColor.SharedPortTreeOccurrence.cluster_connected,
    ``FourColor.SharedPortTreeOccurrence.exterior_connected,
    ``FourColor.PaletteForcing.pair,
    ``FourColor.PaletteForcing.triple,
    ``FourColor.SharedPortTreeCollision.no_field,
    ``FourColor.SharedPortTreeCollision.noCritical,
    ``FourColor.SharedPortTreeCollision.reconstruct,
    ``FourColor.SharedPortTreeAdmitted.sphere,
    ``FourColor.SharedPortTreeAdmitted.odd_exact,
    ``FourColor.SharedPortTreeAdmitted.edges_exact,
    ``FourColor.SharedPortTreeAdmitted.operation,
    ``FourColor.SharedPortTreeAdmitted.supplied,
    ``FourColor.SharedPortTreeAdmitted.parent_reconstruct,
    ``FourColor.SharedPortTreeAdmitted.parent_operation,
    ``FourColor.SharedPortTreeAdmitted.parent_supplied]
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
    `Mettapedia.GraphTheory.FourColor.L0NativeTwoFaceRepair]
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
    if root == ``FourColor.SharedPortTreeCollision.reconstruct then
      for required in [``FourColor.TreeBoundaryRepair.junction_repair,
        ``FourColor.TreeBoundaryRepair.forced_critical,
        ``FourColor.TreeBoundaryGraph.junction_interpretation,
        ``FourColor.SharedPortTreeCollision.noCritical,
        ``FourColor.SharedPortTreeCollision.boundary_geometry,
        ``FourColor.PaletteForcing.pair,
        ``FourColor.PaletteForcing.triple] do
        unless seen.contains required do
          throwError m!"Missing joint tree or actual outside contact: {required}"
    if root == ``FourColor.SharedPortTreeAdmitted.parent_operation then
      for required in [``FourColor.SharedPortTreeAdmitted.parent_dart_injective,
        ``FourColor.SharedPortTreeAdmitted.parent_dart_edge,
        ``FourColor.SharedPortTreeAdmitted.parent_strict,
        ``FourColor.SharedPortTreeAdmitted.parent_reconstruct,
        ``FourColor.SharedPortTreeCollision.reconstruct,
        ``FourColor.SharedPortTreeGeometry.Parent.retained_edges] do
        unless seen.contains required do
          throwError m!"Missing actual parent operation field: {required}"
    if root == ``FourColor.SharedPortTreeAdmitted.parent_supplied then
      for required in [``FourColor.SharedPortTreeAdmitted.sphere,
        ``FourColor.SharedPortTreeAdmitted.minimum,
        ``FourColor.SharedPortTreeAdmitted.upper,
        ``FourColor.SharedPortTreeAdmitted.remote,
        ``FourColor.SharedPortTreeAdmitted.odd_exact,
        ``FourColor.SharedPortTreeAdmitted.low,
        ``FourColor.SharedPortTreeAdmitted.parent_strict,
        ``FourColor.SharedPortTreeAdmitted.projected_edges,
        ``FourColor.SharedPortTreeAdmitted.removed_neighbours,
        ``FourColor.SharedPortTreeOccurrence.occurrence,
        ``FourColor.SharedPortTreeCollision.reconstruct,
        ``FourColor.SharedPortTreeAdmitted.parent_reconstruct] do
        unless seen.contains required do
          throwError m!"Missing admitted tree continuation: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Shared tree repair: {roots.length} roots; {all.toList.length} declarations. \
    Standard axioms only. Arbitrarily large branching trees have exact forced-edge \
    witnesses. Actual outside contacts reject the witness and reconstruct the \
    spherical native control from an admitted twenty-vertex target. Native strict \
    induction, universal geometric supply, source reachability and independent \
    original bases remain open."
