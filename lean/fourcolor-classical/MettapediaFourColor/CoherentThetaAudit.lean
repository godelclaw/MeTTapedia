import MettapediaFourColor.FlippedSparseThetaAdmitted
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.PairedColourPath.exact,
    ``FourColor.PairedColourPath.after_initial,
    ``FourColor.PairedColourPath.blocked_member,
    ``FourColor.CoherentThetaChoice.supplied,
    ``FourColor.CoherentThetaListRepair.palette_repair,
    ``FourColor.CoherentThetaListRepair.repair,
    ``FourColor.CoherentThetaOccurrence.Data.strict_darts,
    ``FourColor.CoherentThetaRepair.repair_core,
    ``FourColor.CoherentThetaRepair.reconstruct,
    ``FourColor.CoherentThetaCarrierRepair.planar_and_faithful,
    ``FourColor.CoherentThetaCarrierRepair.reconstruct,
    ``FourColor.CoherentThetaCarrierRepair.smaller_admissible,
    ``FourColor.FlippedSparseThetaControl.sphere,
    ``FourColor.FlippedSparseThetaControl.reconstruct,
    ``FourColor.FlippedSparseThetaControl.actual_smaller_carrier,
    ``FourColor.FlippedSparseThetaAdmitted.edges_exact,
    ``FourColor.FlippedSparseThetaAdmitted.operation,
    ``FourColor.FlippedSparseThetaAdmitted.reconstruct,
    ``FourColor.FlippedSparseThetaAdmitted.strict_darts,
    ``FourColor.FlippedSparseThetaAdmitted.supplied]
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
    if root == ``FourColor.CoherentThetaRepair.reconstruct then
      for required in [``FourColor.PairedColourPath.exact,
        ``FourColor.PairedColourPath.after_initial,
        ``FourColor.PairedColourPath.blocked_member,
        ``FourColor.CoherentThetaChoice.supplied,
        ``FourColor.CoherentThetaListRepair.repair] do
        unless seen.contains required do
          throwError m!"Missing exact joint path law: {required}"
    if root == ``FourColor.FlippedSparseThetaControl.actual_smaller_carrier then
      for required in [``FourColor.FlippedSparseThetaControl.occurrence,
        ``FourColor.FlippedSparseThetaControl.sphere,
        ``FourColor.FlippedSparseThetaControl.exterior_connected,
        ``FourColor.SingleClusterCarrier.planar_and_faithful,
        ``FourColor.CoherentThetaOccurrence.Data.strict_darts] do
        unless seen.contains required do
          throwError m!"Missing supplied actual carrier geometry: {required}"
    if root == ``FourColor.FlippedSparseThetaAdmitted.operation then
      for required in [``FourColor.FlippedSparseThetaAdmitted.dart_projection_injective,
        ``FourColor.FlippedSparseThetaAdmitted.dart_projection_edge,
        ``FourColor.FlippedSparseThetaAdmitted.strict_darts,
        ``FourColor.CoherentThetaRepair.reconstruct] do
        unless seen.contains required do
          throwError m!"Missing actual joint reduction field: {required}"
    if root == ``FourColor.FlippedSparseThetaAdmitted.supplied then
      for required in [``FourColor.SparseOddWheelAdmitted.sphere,
        ``FourColor.SparseOddWheelAdmitted.minimum,
        ``FourColor.SparseOddWheelAdmitted.upper,
        ``FourColor.SparseOddWheelAdmitted.remote,
        ``FourColor.SparseOddWheelAdmitted.odd_budget,
        ``FourColor.SparseOddWheelAdmitted.low,
        ``FourColor.FlippedSparseThetaAdmitted.strict_darts,
        ``FourColor.FlippedSparseThetaAdmitted.projected_edges,
        ``FourColor.FlippedSparseThetaControl.occurrence,
        ``FourColor.CoherentThetaRepair.reconstruct] do
        unless seen.contains required do
          throwError m!"Missing actual admitted continuation: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Joint theta repair: {roots.length} roots; \
    {all.toList.length} declarations. Standard axioms only. Exact shared \
    endpoint relations handle an arbitrary lower path. The flipped geometric \
    control consumes the actual planar carrier and admitted smaller sphere. \
    Strict native induction remains explicit. Universal sparse supply, \
    original-source reachability, global induction and bases remain open."
