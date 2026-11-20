import MettapediaFourColor.SparseOddWheelAdmitted
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.CycleBoundaryRepair.nonconstant,
    ``FourColor.CycleBoundaryRepair.not_two_colours,
    ``FourColor.JointOddBoundaryChoice.nonconstant,
    ``FourColor.JointOddBoundaryChoice.reconstruct,
    ``FourColor.JointOddWheelOccurrence.Data.strict_darts,
    ``FourColor.JointOddWheelRepair.repair_core,
    ``FourColor.JointOddWheelRepair.reconstruct,
    ``FourColor.JointOddWheelCarrierRepair.planar_and_faithful,
    ``FourColor.JointOddWheelCarrierRepair.reconstruct,
    ``FourColor.JointOddWheelCarrierRepair.smaller_admissible,
    ``FourColor.SparseOddWheelControl.reconstruct,
    ``FourColor.SparseOddWheelControl.actual_smaller_carrier,
    ``FourColor.SparseOddWheelAdmitted.sphere,
    ``FourColor.SparseOddWheelAdmitted.coordinates_exact,
    ``FourColor.SparseOddWheelAdmitted.edges_exact,
    ``FourColor.SparseOddWheelAdmitted.operation,
    ``FourColor.SparseOddWheelAdmitted.reconstruct,
    ``FourColor.SparseOddWheelAdmitted.strict_darts,
    ``FourColor.SparseOddWheelAdmitted.supplied]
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
    if root == ``FourColor.JointOddWheelRepair.reconstruct then
      for required in [``FourColor.JointOddBoundaryChoice.reconstruct,
        ``FourColor.JointOddBoundaryChoice.nonconstant,
        ``FourColor.CycleBoundaryRepair.not_two_colours,
        ``FourColor.CycleBoundaryRepair.nonconstant] do
        unless seen.contains required do
          throwError m!"Missing uniform coupled-boundary law: {required}"
    if root == ``FourColor.SparseOddWheelControl.actual_smaller_carrier then
      for required in [``FourColor.SparseOddWheelControl.occurrence,
        ``FourColor.SparseOddWheelControl.sphere,
        ``FourColor.SparseOddWheelControl.exterior_connected,
        ``FourColor.SingleClusterCarrier.planar_and_faithful,
        ``FourColor.JointOddWheelOccurrence.Data.strict_darts] do
        unless seen.contains required do
          throwError m!"Missing supplied actual carrier geometry: {required}"
    if root == ``FourColor.SparseOddWheelAdmitted.operation then
      for required in [``FourColor.SparseOddWheelAdmitted.dart_projection_injective,
        ``FourColor.SparseOddWheelAdmitted.dart_projection_edge,
        ``FourColor.SparseOddWheelAdmitted.strict_darts,
        ``FourColor.JointOddWheelRepair.reconstruct] do
        unless seen.contains required do
          throwError m!"Missing actual joint reduction field: {required}"
    if root == ``FourColor.SparseOddWheelAdmitted.supplied then
      for required in [``FourColor.SparseOddWheelAdmitted.sphere,
        ``FourColor.SparseOddWheelAdmitted.minimum,
        ``FourColor.SparseOddWheelAdmitted.upper,
        ``FourColor.SparseOddWheelAdmitted.remote,
        ``FourColor.SparseOddWheelAdmitted.odd_budget,
        ``FourColor.SparseOddWheelAdmitted.low,
        ``FourColor.SparseOddWheelAdmitted.strict_darts,
        ``FourColor.SparseOddWheelAdmitted.projected_edges,
        ``FourColor.SparseOddWheelAdmitted.removed_neighbours,
        ``FourColor.SparseOddWheelControl.occurrence,
        ``FourColor.JointOddWheelRepair.reconstruct] do
        unless seen.contains required do
          throwError m!"Missing actual admitted control continuation: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Joint odd-boundary repair: {roots.length} roots; \
    {all.toList.length} declarations. Standard axioms only. The shared-choice \
    law is uniform in both cycle lengths. Actual geometric control, planar \
    carrier, admitted smaller sphere and complete reconstruction are consumed. \
    The strict native induction hypothesis remains explicit. Universal sparse \
    supply, original-source reachability, global induction and bases remain open."
