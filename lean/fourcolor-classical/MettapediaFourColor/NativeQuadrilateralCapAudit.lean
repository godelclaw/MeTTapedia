import MettapediaFourColor.TwoTipRepeatedExtraFillings
import MettapediaFourColor.NativeQuadrilateralGraph
import Lean.Util.CollectAxioms

/-! Dependency audit of actual disk cones, diagonal fillings and whole-shore transport. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.NativeDiskFaces.inner_cube,
    ``FourColor.NativeDiskFaces.source_injective,
    ``FourColor.NativeDiskFaces.target_injective,
    ``FourColor.NativeDiskFaces.source_adjacent,
    ``FourColor.NativeDiskFaces.vertex_surjective,
    ``FourColor.NativeDiskStellation.geometry,
    ``FourColor.NativeDiskStellation.endpoint_injective,
    ``FourColor.NativeDiskStellation.old_adj,
    ``FourColor.NativeDiskStellation.neighbours_clique,
    ``FourColor.NativeDiskCone.exists_sphere,
    ``FourColor.NativeDiskCone.sphere,
    ``FourColor.NativeDiskCone.carrier_count,
    ``FourColor.NativeDiskCone.old_adj,
    ``FourColor.NativeDiskCone.apex_adj,
    ``FourColor.NativeDiskCone.apex_degree,
    ``FourColor.NativeDiskCone.retainedColouring,
    ``FourColor.NativeDiskCone.old_degree,
    ``FourColor.NativeDiskCone.darts,
    ``FourColor.NativeQuadrilateralFilling.sphere,
    ``FourColor.NativeQuadrilateralFilling.darts,
    ``FourColor.NativeQuadrilateralFilling.project_old,
    ``FourColor.NativeQuadrilateralFilling.retainedColouring,
    ``FourColor.NativeQuadrilateralGraph.equiv,
    ``FourColor.NativeQuadrilateralGraph.endpoint_value,
    ``FourColor.NativeQuadrilateralGraph.endpoints_distinct,
    ``FourColor.NativeQuadrilateralGraph.iso,
    ``FourColor.NativeQuadrilateralGraph.diagonal,
    ``FourColor.FourCycleFilledShore.four,
    ``FourColor.FourCycleFilledShore.sphere_geometry,
    ``FourColor.FourCycleFilledShore.darts,
    ``FourColor.FourCycleFilledShore.budget,
    ``FourColor.FourCycleFilledShore.strict_darts,
    ``FourColor.FourCycleFilledShore.retainedColouring,
    ``FourColor.TwoTipRepeatedExtraFillings.supplied]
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
    unless env.contains root do throwError m!"Missing native cap construction root: {root}"
    let mut todo := [root]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let name := todo.head!
      todo := todo.tail!
      if !seen.contains name then
        seen := seen.insert name
        all := all.insert name
        if forbidden.any (·.isPrefixOf name) then
          throwError m!"Forbidden native cap construction dependency in {root}: {name}"
        if let some declaration := env.find? name then
          todo := declaration.getUsedConstantsAsSet.toList ++ todo
    if root == ``FourColor.NativeQuadrilateralFilling.sphere then
      for required in [``FourColor.NativeDiskCone.sphere,
          ``FourColor.NativeDiskStellation.geometry,
          ``FourColor.SimplicialSphericalPruning.retained,
          ``FourColor.QuadrilateralHoleFilling.sphere] do
        unless seen.contains required do
          throwError m!"Missing actual cone or filling geometry: {required}"
    if root == ``FourColor.NativeQuadrilateralGraph.iso then
      for required in [``FourColor.QuadrilateralHoleFilling.adjacency,
          ``FourColor.NativeDiskCone.old_adj,
          ``FourColor.NativeQuadrilateralGraph.old_witness] do
        unless seen.contains required do
          throwError m!"Missing complete graph interpretation: {required}"
    if root == ``FourColor.TwoTipRepeatedExtraFillings.supplied then
      for required in [``FourColor.TwoTipRepeatedExtraDisks.supplied,
          ``FourColor.FourCycleFilledShore.sphere_geometry,
          ``FourColor.FourCycleFilledShore.darts,
          ``FourColor.NativeQuadrilateralFilling.darts] do
        unless seen.contains required do
          throwError m!"Missing actual two-shore construction or strict size: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected native cap construction axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Native quadrilateral caps: {roots.length} roots, {all.toList.length} \
    declarations, standard axioms only. Actual disk cones preserve the whole \
    old graph and have exact boundary degree and dart counts. Spoke fillings \
    give spheres with two additional disk darts; both repeated-extra shores \
    omit at least eight source darts. Restricted admission, ordered alignment \
    of the two diagonals and universal induction remain open."
