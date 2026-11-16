import MettapediaFourColor.TriangularDiskBoundary
import MettapediaFourColor.GeometricExteriorCorner
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.NativeVertexCycleSupply.cyclic,
    ``FourColor.NativeVertexCycleSupply.primal_connected,
    ``FourColor.TriangularDiskDouble.flip_flip,
    ``FourColor.TriangularDiskDouble.source_turn,
    ``FourColor.TriangularDiskDouble.native_triangles,
    ``FourColor.TriangularDiskDouble.frontHom,
    ``FourColor.TriangularDiskDouble.pullback,
    ``FourColor.TriangularDiskDouble.degree_interior,
    ``FourColor.TriangularDiskDouble.degree_boundary,
    ``FourColor.TriangularDiskDouble.even_degrees,
    ``FourColor.TriangularDiskDouble.vertex_count,
    ``FourColor.TriangularDiskDouble.dart_count,
    ``FourColor.TriangularDiskDouble.euler,
    ``FourColor.TriangularDiskDouble.edges_have_inner_face,
    ``FourColor.TriangularDiskDouble.inner_corners_cover,
    ``FourColor.TriangularDiskDouble.inner_star_connected,
    ``FourColor.TriangularDiskDouble.inner_connected,
    ``FourColor.TriangularDiskDouble.double_connected,
    ``FourColor.TriangularDiskDouble.component_count,
    ``FourColor.TriangularDiskDouble.geometry,
    ``FourColor.TriangularDiskDouble.three_colourable,
    ``FourColor.TriangularDiskBoundary.ring_exact,
    ``FourColor.TriangularDiskBoundary.outer_simple,
    ``FourColor.TriangularDiskBoundary.inner_triangles,
    ``FourColor.TriangularDiskBoundary.three_colourable,
    ``FourColor.GeometricExteriorField.three_colourable,
    ``FourColor.GeometricExteriorField.ambient_field,
    ``FourColor.GeometricExteriorCorner.corner,
    ``FourColor.GeometricExteriorCorner.exchange]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.Bulk,
    `FourColor.Present, `FourColor.Configurations,
    `FourColor.theConfig, `FourColor.theRedpart, `FourColor.Discharge,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.TriangleChainComplete,
    `FourColor.P2Replay62, `FourColor.WheelComplete,
    `FourColor.DiamondProfileData, `FourColor.WheelRepairData,
    `FourColor.ExceptionalRepairData, `FourColor.check_reducible_valid,
    `FourColor.check_reducible_valid_num, `FourColor.check_reducible_valid_at,
    `FourColor.Hypermap.MinimalCounterExample,
    `FourColor.MinimalExceptionalEmbedding]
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
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Native disk doubling and exterior fields: {roots.length} roots; {all.toList.length} declarations."
