import MettapediaFourColor.TwoTipRepeatedExtraContinuation
import Lean.Util.CollectAxioms

/-! Audit actual disk closure, compatible witnesses and the whole repeated-extra consumer. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let independent := [``FourColor.NativeDiskTraceClosure.cyclic,
    ``FourColor.NativeDiskTraceClosure.mem_ring,
    ``FourColor.NativeDiskTraceClosure.length_ring,
    ``FourColor.NativeDiskTraceClosure.closed,
    ``FourColor.NativeQuadrilateralBoundaryOrder.face_card,
    ``FourColor.NativeQuadrilateralBoundaryOrder.step,
    ``FourColor.NativeQuadrilateralBoundaryOrder.injective,
    ``FourColor.NativeQuadrilateralBoundaryOrder.vertices_injective,
    ``FourColor.NativeQuadrilateralBoundaryOrder.ring_eq,
    ``FourColor.NativeQuadrilateralBoundaryOrder.index_injective,
    ``FourColor.NativeQuadrilateralBoundaryOrder.ordered,
    ``FourColor.NativeQuadrilateralTraceClosure.closed,
    ``FourColor.FourCycleShoreTraceClosure.closed,
    ``FourColor.FourCycleGeometricGluing.colourable]
  let conditional := [``FourColor.TwoTipRepeatedExtraContinuation.colourable]
  let forbidden := [`sorryAx, `Lean.ofReduceBool,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.TriangleChainComplete,
    `FourColor.Present, `FourColor.Reduce, `FourColor.Configurations,
    `FourColor.theConfig, `FourColor.theRedpart, `FourColor.Discharge,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `FourColor.P2Replay62, `FourColor.Hypermap.MinimalCounterExample,
    `FourColor.checkCert_sound, `FourColor.check_reducible_valid,
    `FourColor.reducibility, `FourColor.reducible_all]
  let recursive := [`FourColor.NativeTwoSeamContinuation.Smaller,
    `FourColor.NativeSourceReturnFrontier.SourceSmaller]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut all : NameSet := {}
  for root in independent ++ conditional do
    unless env.contains root do throwError m!"Missing repeated-extra gluing root: {root}"
    let mut todo := [root]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let name := todo.head!
      todo := todo.tail!
      if !seen.contains name then
        seen := seen.insert name
        all := all.insert name
        if forbidden.any (·.isPrefixOf name) then
          throwError m!"Forbidden repeated-extra gluing dependency in {root}: {name}"
        if independent.contains root && recursive.any (·.isPrefixOf name) then
          throwError m!"Disk geometry or joint gluing assumes recursive colouring: {root}, {name}"
        if let some declaration := env.find? name then
          todo := declaration.getUsedConstantsAsSet.toList ++ todo
    if root == ``FourColor.NativeDiskTraceClosure.closed then
      for required in [``FourColor.NativeDiskTraceClosure.cyclic,
          ``FourColor.GraphDiskEuler.planar,
          ``FourColor.PlanarGraphBoundaryClosure.rotation_closed,
          ``FourColor.Hypermap.Kempe_map] do
        unless seen.contains required do
          throwError m!"Missing faithful actual disk Kempe dependency: {required}"
    if root == ``FourColor.FourCycleGeometricGluing.colourable then
      for required in [``FourColor.FourCycleShoreTraceClosure.closed,
          ``FourColor.NativeQuadrilateralBoundaryOrder.ordered,
          ``FourColor.GraphTraceSymmetry.iso_closed,
          ``FourColor.FourCycleJointColouring.compatible,
          ``FourColor.FourCycleShoreReconstruction.reconstruct,
          ``FourColor.CycleFaceShores.cover,
          ``FourColor.CycleFaceShores.intersection,
          ``FourColor.CycleFaceShores.no_cross] do
        unless seen.contains required do
          throwError m!"Missing actual joint shore witness: {required}"
    if conditional.contains root then
      for required in [``FourColor.TwoTipRepeatedExtraDisks.supplied,
          ``FourColor.NativeSphericalCycleCut.exists_cut,
          ``FourColor.TwoTipHubCapAdmission.shore_with_hub_inequality,
          ``FourColor.TwoTipTipCapComplete.shore_with_tip_inequality,
          ``FourColor.TwoTipHubCapAdmission.strict_darts,
          ``FourColor.TwoTipTipCapContinuation.strict_darts,
          ``FourColor.FourCycleGeometricGluing.colourable,
          ``FourColor.NativeTwoSeamContinuation.Smaller,
          ``FourColor.NativeSourceReturnFrontier.SourceSmaller] do
        unless seen.contains required do
          throwError m!"Missing supplied strict repeated-extra continuation: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected repeated-extra gluing axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Repeated-extra gluing: {independent.length} independent geometric and \
    joint-witness roots and {conditional.length} explicit conditional source root; \
    {all.toList.length} declarations, standard axioms only. Actual disk geometry \
    supplies ordered Kempe closure. Both diagonal continuations on both shores \
    select compatible complete witnesses and colour the entire recognized source. \
    The two parent induction hypotheses, other frontier branches, independent \
    small original bases and universal five/six coverage remain open."
