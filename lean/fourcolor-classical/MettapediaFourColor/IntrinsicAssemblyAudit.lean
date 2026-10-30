import MettapediaFourColor.IntrinsicSphericalAssembly
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.CliqueSeparatorColouring.align,
    ``FourColor.CliqueSeparatorColouring.reconstruct,
    ``FourColor.IntrinsicCliqueAtoms.exists_maximal,
    ``FourColor.IntrinsicCliqueAtoms.lies_in_one_shore,
    ``FourColor.IntrinsicCliqueAtoms.recognized_shores,
    ``FourColor.IntrinsicCliqueAtoms.recognized_union,
    ``FourColor.IntrinsicCliqueAtoms.colorable_of_atoms,
    ``FourColor.IntrinsicEulerianPieces.base_or_split,
    ``FourColor.IntrinsicEulerianPieces.four_colourable,
    ``FourColor.EmbeddedCorePlanarity.plane_return,
    ``FourColor.InducedSphericalRotation.cyclic,
    ``FourColor.InducedSphericalRotation.euler,
    ``FourColor.CliqueShoreGeometry.connected_shores,
    ``FourColor.CliqueShoreGeometry.strict_darts,
    ``FourColor.InducedDartCounting.split_count,
    ``FourColor.SphericalTriangulationBounds.face_not_two_of_connected,
    ``FourColor.SphericalTriangulationBounds.triangular_of_tight,
    ``FourColor.SphericalTriangleCuts.shore_spheres,
    ``FourColor.SphericalCliqueSeparators.triangle,
    ``FourColor.IntrinsicSphericalAssembly.cut_of_split,
    ``FourColor.IntrinsicSphericalAssembly.supplied_cut,
    ``FourColor.IntrinsicSphericalAssembly.reconstruct,
    ``FourColor.IntrinsicSphericalAssembly.colourability_and_reduction]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.Bulk,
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
  logInfo m!"Intrinsic spherical assembly: {roots.length} roots; {all.toList.length} declarations."
