import MettapediaFourColor.TwoTipHatChordOrderedCones
import Lean.Util.CollectAxioms

/-! Audit exact pentagonal shore geometry, whole witness pullback and strict cone descent. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.ShortInvariantPermutation.cycle,
    ``FourColor.NativeFiveSideFaces.cycle,
    ``FourColor.NativeFiveSideFaces.period,
    ``FourColor.NativeFiveSideFaces.orbit,
    ``FourColor.NativeFiveSideBoundary.face_darts,
    ``FourColor.NativeFiveSideBoundary.vertices_injective,
    ``FourColor.NativeFiveSideBoundary.outer_simple,
    ``FourColor.NativeFiveSideBoundary.inner_triangles,
    ``FourColor.FiveCycleNativeDisk.graphIso,
    ``FourColor.FiveCycleNativeDisk.disk,
    ``FourColor.FiveCycleNativeDisk.interior_degree,
    ``FourColor.FiveCycleNativeDisk.shoreColouring,
    ``FourColor.FiveCycleNativeDisk.strict_darts,
    ``FourColor.FiveCycleNativePorts.port_value,
    ``FourColor.FiveCycleNativePorts.port_injective,
    ``FourColor.FiveCycleNativePorts.adjacency,
    ``FourColor.FiveCycleNativePorts.boundary_iff,
    ``FourColor.FiveCycleUnfilledShore.two_missing,
    ``FourColor.FiveCycleUnfilledShore.strict_cone_vertices,
    ``FourColor.FiveCycleNativeCone.spherical,
    ``FourColor.FiveCycleNativeCone.port_injective,
    ``FourColor.FiveCycleNativeCone.port_adjacency,
    ``FourColor.FiveCycleNativeCone.apex_degree,
    ``FourColor.FiveCycleNativeCone.apex_ports,
    ``FourColor.FiveCycleNativeCone.vertices,
    ``FourColor.FiveCycleNativeCone.darts,
    ``FourColor.FiveCycleNativeCone.strict_darts,
    ``FourColor.FiveCycleNativeCone.shoreColouring,
    ``FourColor.TwoTipHatChordCones.supplied,
    ``FourColor.FiveCycleNativeDisk.graphIso_value,
    ``FourColor.NativePentagonalBoundaryOrder.ordered,
    ``FourColor.NativePentagonalTraceClosure.closed,
    ``FourColor.FiveCycleOrderedInterface.iso_port,
    ``FourColor.FiveCycleOrderedInterface.inverse_port,
    ``FourColor.FiveCycleOrderedInterface.ordered,
    ``FourColor.FiveCycleOrderedInterface.closed,
    ``FourColor.FiveCycleOrderedInterface.cone_at_port,
    ``FourColor.FiveCycleOrderedInterface.cone_whole_field,
    ``FourColor.TwoTipHatChordOrderedCones.supplied,
    ``FourColor.PentagonalBoundaryDegree.minimum,
    ``FourColor.FiveCycleNativeDegreeSum.degree_sum,
    ``FourColor.FiveCycleConeDegree.complementary_sum,
    ``FourColor.FiveCycleConeDegree.old_upper,
    ``FourColor.FiveCycleConeDegree.minimum,
    ``FourColor.FiveCycleConeDegree.off_core_upper,
    ``FourColor.TwoTipHatChordOrderedCones.cap_profile,
    ``FourColor.FiveCycleOrderedInterface.cone_avoids_apex,
    ``FourColor.FiveCycleFanFillings.spherical,
    ``FourColor.FiveCycleFanFillings.old_surjective,
    ``FourColor.FiveCycleFanFillings.preserved,
    ``FourColor.FiveCycleFanFillings.root_adjacent,
    ``FourColor.FiveCycleFanFillings.darts,
    ``FourColor.FiveCycleFanFillings.strict_darts,
    ``FourColor.FiveCycleFanFillings.strict_filling,
    ``FourColor.FiveCycleFanFillings.sourceColour,
    ``FourColor.FiveCycleFanFillings.at_port,
    ``FourColor.FiveCycleFanFillings.root_different]
  let forbidden := [`sorryAx, `Lean.ofReduceBool,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.TriangleChainComplete,
    `FourColor.Present, `FourColor.Reduce, `FourColor.Configurations,
    `FourColor.theConfig, `FourColor.theRedpart, `FourColor.Discharge,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `FourColor.P2Replay62, `FourColor.Hypermap.MinimalCounterExample,
    `FourColor.GraphBackedVertexMinimalTaitCounterexample,
    `FourColor.checkCert_sound, `FourColor.check_reducible_valid,
    `FourColor.reducibility, `FourColor.reducible_all,
    `FourColor.NativeTwoSeamContinuation.Smaller,
    `FourColor.NativeSourceReturnFrontier.SourceSmaller]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut all : NameSet := {}
  for root in roots do
    unless env.contains root do throwError m!"Missing pentagonal-cone root: {root}"
    let mut todo := [root]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let name := todo.head!
      todo := todo.tail!
      if !seen.contains name then
        seen := seen.insert name
        all := all.insert name
        if forbidden.any (·.isPrefixOf name) then
          throwError m!"Forbidden pentagonal-cone dependency in {root}: {name}"
        if let some declaration := env.find? name then
          todo := declaration.getUsedConstantsAsSet.toList ++ todo
    if root == ``FourColor.TwoTipHatChordCones.supplied then
      for required in [``FourColor.TwoTipHatChordSupply.supplied,
          ``FourColor.TwoTipHatChordSupply.unfilled,
          ``FourColor.NativeSphericalCycleCut.exists_cut,
          ``FourColor.FiveCycleNativeDisk.disk,
          ``FourColor.NativeDiskCone.sphere,
          ``FourColor.FiveCycleUnfilledShore.two_missing,
          ``FourColor.FiveCycleNativeCone.strict_darts] do
        unless seen.contains required do
          throwError m!"Missing actual source-to-cone dependency: {required}"
    if root == ``FourColor.FiveCycleNativeCone.shoreColouring then
      for required in [``FourColor.FiveCycleNativeDisk.graphIso,
          ``FourColor.NativeFaceSideShore.adjacency,
          ``FourColor.NativeFaceSideShore.incident,
          ``FourColor.NativeFaceSideShore.member,
          ``FourColor.NativeDiskCone.retainedColouring] do
        unless seen.contains required do
          throwError m!"Missing whole-shore witness transport: {required}"
    if root == ``FourColor.FiveCycleOrderedInterface.closed then
      for required in [``FourColor.NativePentagonalBoundaryOrder.ordered,
          ``FourColor.NativePentagonalTraceClosure.closed,
          ``FourColor.NativeDiskTraceClosure.closed,
          ``FourColor.GraphDiskEuler.planar,
          ``FourColor.PlanarGraphBoundaryClosure.rotation_closed,
          ``FourColor.FiveCycleOrderedInterface.iso_port] do
        unless seen.contains required do
          throwError m!"Missing actual ordered closure dependency: {required}"
    if root == ``FourColor.TwoTipHatChordOrderedCones.supplied then
      for required in [``FourColor.TwoTipHatChordCones.supplied,
          ``FourColor.FiveCycleNativeCone.strict_darts,
          ``FourColor.FiveCycleOrderedInterface.closed,
          ``FourColor.TwoTipHatChordOrderedCones.cap_profile,
          ``FourColor.FiveCycleConeDegree.minimum,
          ``FourColor.FiveCycleConeDegree.off_core_upper,
          ``FourColor.FiveCycleFanFillings.spherical,
          ``FourColor.FiveCycleFanFillings.strict_filling] do
        unless seen.contains required do
          throwError m!"Missing two-shore ordered consumer dependency: {required}"
    if root == ``FourColor.FiveCycleFanFillings.spherical then
      for required in [``FourColor.FiveCycleNativeCone.spherical,
          ``FourColor.FanHoleStar.sphere_filled] do
        unless seen.contains required do
          throwError m!"Missing actual fan filling geometry: {required}"
    if root == ``FourColor.FiveCycleFanFillings.root_different then
      for required in [``FourColor.FanHoleStar.dart_edge_or_equal,
          ``FourColor.FiveCycleFanFillings.sourceColour,
          ``FourColor.FiveCycleFanFillings.at_port,
          ``FourColor.FiveCycleOrderedInterface.inverse_port] do
        unless seen.contains required do
          throwError m!"Missing complete source-root witness contract: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected pentagonal cone axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Actual pentagonal cones: {roots.length} roots, {all.toList.length} \
    declarations, standard axioms only. Source face cuts supply simple actual \
    pentagonal disks. The cone preserves every old shore vertex and edge, \
    adds exactly ten disk darts, and has strictly fewer source darts for an \
    unfilled minimum-five source. Both closing-hat shores consume the law. \
    Facial order and actual source colours agree, and both whole shore \
    relations are Kempe closed in the same original port order. Actual \
    cones have minimum degree four and off-core upper bound six. Five \
    source-rooted spherical fan fillings are also supplied on each shore, \
    each with four additional disk darts and a complete witness in which \
    the root differs from every other port. Recursive admission, compatible \
    five-port witnesses, independent bases and universal colouring remain open."
