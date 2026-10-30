import MettapediaFourColor.IntrinsicAssemblyConsumers
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.BipyramidDarts.geometry,
    ``FourColor.BipyramidDarts.simple_sphere,
    ``FourColor.BipyramidDarts.degree_rim,
    ``FourColor.BipyramidDarts.atomic,
    ``FourColor.FiniteBipyramid.sphere,
    ``FourColor.FiniteBipyramid.even_recognized,
    ``FourColor.FiniteBipyramid.unbounded_recognized,
    ``FourColor.TriangularFaceVertices.source_injective,
    ``FourColor.TriangularFaceVertices.target_adjacent,
    ``FourColor.CliqueAtomEmbeddings.atom_map_iff,
    ``FourColor.IntrinsicPieceEmbeddings.base_map,
    ``FourColor.IntrinsicPieceEmbeddings.recognized_induced,
    ``FourColor.SimplicialPieceRecognition.recognized_extension,
    ``FourColor.SphericalStellation.sphere,
    ``FourColor.StellationRecognition.recognized,
    ``FourColor.SimplicialSphericalPruning.one,
    ``FourColor.SimplicialSphericalPruning.retained,
    ``FourColor.SelectedFaceInsertions.sphere,
    ``FourColor.SelectedFaceInsertions.recognized,
    ``FourColor.SelectedFaceInsertions.carrier_count,
    ``FourColor.InsertedApexDegree.degree,
    ``FourColor.IntrinsicAssemblyConsumers.grow_link,
    ``FourColor.IntrinsicAssemblyConsumers.nested_count,
    ``FourColor.IntrinsicAssemblyConsumers.branched_count,
    ``FourColor.IntrinsicAssemblyConsumers.nested_colourable,
    ``FourColor.IntrinsicAssemblyConsumers.branched_colourable,
    ``FourColor.IntrinsicAssemblyConsumers.nested_cut,
    ``FourColor.IntrinsicAssemblyConsumers.branched_cut]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.Bulk, `FourColor.Present, `FourColor.Configurations,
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
  logInfo m!"Intrinsic assembly consumers: {roots.length} roots; {all.toList.length} declarations."
