import MettapediaFourColor.FourCycleOrderedFillings
import MettapediaFourColor.TwoTipRepeatedExtraDegrees
import Lean.Util.CollectAxioms

/-! Audit of ordered native quadrilateral fillings and joint shore degree bounds. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.FourCycleNativePorts.port_value,
    ``FourColor.FourCycleNativePorts.port_injective,
    ``FourColor.FourCycleNativePorts.adjacency,
    ``FourColor.FourCycleNativePorts.port_boundary,
    ``FourColor.FourCycleNativePorts.boundary_iff,
    ``FourColor.QuadrilateralDiagonalPorts.endpoint_one,
    ``FourColor.QuadrilateralDiagonalPorts.endpoint_boundary,
    ``FourColor.QuadrilateralDiagonalPorts.endpoint_adjacent,
    ``FourColor.QuadrilateralDiagonalPorts.endpoints,
    ``FourColor.QuadrilateralDiagonalPorts.different,
    ``FourColor.FourCycleOrderedFillings.boundary_ports,
    ``FourColor.FourCycleOrderedFillings.port_edges,
    ``FourColor.FourCycleOrderedFillings.geometry,
    ``FourColor.FourCycleOrderedFillings.darts,
    ``FourColor.FourCycleOrderedFillings.strict_darts,
    ``FourColor.FourCycleOrderedFillings.endpoints,
    ``FourColor.FourCycleOrderedFillings.native_different,
    ``FourColor.FourCycleOrderedFillings.iso_port,
    ``FourColor.FourCycleOrderedFillings.at_port,
    ``FourColor.FourCycleOrderedFillings.different,
    ``FourColor.FourCycleOrderedFillings.diagonal02,
    ``FourColor.FourCycleOrderedFillings.diagonal13,
    ``FourColor.NativeFaceSideDegreeSum.degree_sum,
    ``FourColor.FourCycleNativeDegreeSum.cut_degree,
    ``FourColor.FourCycleNativeDegreeSum.degree_sum,
    ``FourColor.NativeThreeNeighbours.adjacent,
    ``FourColor.QuadrilateralBoundaryDegree.minimum,
    ``FourColor.FourCycleNativeDegreeSum.minimum,
    ``FourColor.FourCycleNativeDegreeSum.upper,
    ``FourColor.TwoTipRepeatedExtraDegrees.boundary_bounds,
    ``FourColor.TwoTipRepeatedExtraDegrees.supplied]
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
    unless env.contains root do throwError m!"Missing ordered quadrilateral root: {root}"
    let mut todo := [root]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let name := todo.head!
      todo := todo.tail!
      if !seen.contains name then
        seen := seen.insert name
        all := all.insert name
        if forbidden.any (·.isPrefixOf name) then
          throwError m!"Forbidden ordered quadrilateral dependency in {root}: {name}"
        if let some declaration := env.find? name then
          todo := declaration.getUsedConstantsAsSet.toList ++ todo
    if root == ``FourColor.FourCycleOrderedFillings.diagonal02 ||
        root == ``FourColor.FourCycleOrderedFillings.diagonal13 then
      for required in [``FourColor.FourCycleNativeDisk.shoreColouring,
          ``FourColor.FourCycleNativeDisk.graphIso,
          ``FourColor.QuadrilateralDiagonalPorts.different,
          ``FourColor.NativeQuadrilateralGraph.diagonal] do
        unless seen.contains required do
          throwError m!"Missing actual source colouring transport in {root}: {required}"
    if root == ``FourColor.FourCycleNativeDegreeSum.upper then
      for required in [``FourColor.NativeFaceSideDegreeSum.degree_sum,
          ``FourColor.FourCycleNativeDegreeSum.cut_degree,
          ``FourColor.QuadrilateralBoundaryDegree.minimum] do
        unless seen.contains required do
          throwError m!"Missing joint degree accounting in {root}: {required}"
    if root == ``FourColor.TwoTipRepeatedExtraDegrees.supplied then
      for required in [``FourColor.TwoTipRepeatedExtraDisks.supplied,
          ``FourColor.FourCycleNativeDegreeSum.upper,
          ``FourColor.FourCycleNativeDegreeSum.minimum] do
        unless seen.contains required do
          throwError m!"Missing actual repeated-extra degree supply: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected ordered quadrilateral axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Ordered native quadrilaterals: {roots.length} roots, {all.toList.length} \
    declarations, standard axioms only. Both actual diagonals preserve their \
    original source inequalities under complete colouring transport. Cut \
    ports have exact joint degrees and disk degree at least three. Both \
    repeated-extra shores have non-hub boundary degrees from three to five. \
    Filled-cap admission, exhaustive geometric supply and universal \
    colouring induction remain open."
