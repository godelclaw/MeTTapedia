import MettapediaFourColor.SparseJointPendantAdmitted
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.PendantPathRepair.anchored,
    ``FourColor.PendantPathRepair.repair,
    ``FourColor.JointPendantCycleRepair.repair,
    ``FourColor.JointPendantOccurrence.Data.strict_darts,
    ``FourColor.JointPendantRepair.repair_core,
    ``FourColor.JointPendantRepair.reconstruct,
    ``FourColor.JointPendantCarrierRepair.planar_and_faithful,
    ``FourColor.JointPendantCarrierRepair.reconstruct,
    ``FourColor.JointPendantCarrierRepair.smaller_admissible,
    ``FourColor.SparseJointPendantControl.reconstruct,
    ``FourColor.SparseJointPendantControl.actual_smaller_carrier,
    ``FourColor.SparseJointPendantAdmitted.sphere,
    ``FourColor.SparseJointPendantAdmitted.odd_exact,
    ``FourColor.SparseJointPendantAdmitted.edges_exact,
    ``FourColor.SparseJointPendantAdmitted.operation,
    ``FourColor.SparseJointPendantAdmitted.supplied,
    ``FourColor.SparseJointPendantAdmitted.parent_operation,
    ``FourColor.SparseJointPendantAdmitted.parent_supplied]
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
    if root == ``FourColor.JointPendantRepair.reconstruct then
      for required in [``FourColor.PendantPathRepair.repair,
        ``FourColor.JointPendantCycleRepair.repair,
        ``FourColor.CycleBoundaryRepair.nonconstant] do
        unless seen.contains required do
          throwError m!"Missing joint attached-path reconstruction: {required}"
    if root == ``FourColor.SparseJointPendantControl.actual_smaller_carrier then
      for required in [``FourColor.SparseJointPendantControl.occurrence,
        ``FourColor.SparseDegreeListObstruction.Post.sphere,
        ``FourColor.SparseJointPendantControl.exterior_connected,
        ``FourColor.SingleClusterCarrier.planar_and_faithful,
        ``FourColor.JointPendantOccurrence.Data.strict_darts] do
        unless seen.contains required do
          throwError m!"Missing actual carrier geometry: {required}"
    if root == ``FourColor.SparseJointPendantAdmitted.parent_operation then
      for required in [``FourColor.SparseJointPendantAdmitted.parent_dart_injective,
        ``FourColor.SparseJointPendantAdmitted.parent_dart_edge,
        ``FourColor.SparseJointPendantAdmitted.parent_strict,
        ``FourColor.JointPendantRepair.reconstruct,
        ``FourColor.NativeThreeStar.reconstruct] do
        unless seen.contains required do
          throwError m!"Missing actual parent reduction field: {required}"
    if root == ``FourColor.SparseJointPendantAdmitted.parent_supplied then
      for required in [``FourColor.SparseJointPendantAdmitted.sphere,
        ``FourColor.SparseJointPendantAdmitted.minimum,
        ``FourColor.SparseJointPendantAdmitted.upper,
        ``FourColor.SparseJointPendantAdmitted.remote,
        ``FourColor.SparseJointPendantAdmitted.odd_exact,
        ``FourColor.SparseJointPendantAdmitted.low,
        ``FourColor.SparseJointPendantAdmitted.strict_darts,
        ``FourColor.SparseJointPendantAdmitted.projected_edges,
        ``FourColor.SparseJointPendantAdmitted.removed_neighbours,
        ``FourColor.SparseJointPendantControl.occurrence,
        ``FourColor.JointPendantRepair.reconstruct,
        ``FourColor.SparseDegreeListNativeControl.iso,
        ``FourColor.NativeThreeStar.reconstruct] do
        unless seen.contains required do
          throwError m!"Missing admitted shared-pendant continuation: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Joint pendant repair: {roots.length} roots; \
    {all.toList.length} declarations. Standard axioms only. The cycle and \
    other arms have unbounded length. A single complete quotient field \
    supplies all shared observations. Actual geometry, admitted ten-odd \
    target and dart ancestry reconstruct the saturated native parent. \
    Native strict induction, universal geometric supply, original-source \
    reachability and independent original bases remain open."
