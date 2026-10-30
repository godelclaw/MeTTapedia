import MettapediaFourColor.IntrinsicAssemblyConsumers
import MettapediaFourColor.IntrinsicParityColouring
import MettapediaFourColor.OddBipyramidReduction
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.EulerianColouring.three_colourable,
    ``FourColor.EulerianSimpleColouring.four_colourable,
    ``FourColor.EulerianFourStarSupply.supplied_fold,
    ``FourColor.EulerianFourStar.degree_four_reduction,
    ``FourColor.IntrinsicCliqueAtoms.colorable_of_atoms,
    ``FourColor.CliqueSeparatorColouring.reconstruct,
    ``FourColor.IntrinsicSphericalAssembly.supplied_cut,
    ``FourColor.IntrinsicSphericalAssembly.reconstruct,
    ``FourColor.SphericalAtomGeometry.maximal_sphere,
    ``FourColor.IntrinsicParityColouring.recognition_iff,
    ``FourColor.IntrinsicParityColouring.four_colourable,
    ``FourColor.IntrinsicParityColouring.native_reduction,
    ``FourColor.FiniteBipyramid.unbounded_recognized,
    ``FourColor.SphericalStellation.sphere,
    ``FourColor.SelectedFaceInsertions.sphere,
    ``FourColor.SelectedFaceInsertions.recognized,
    ``FourColor.InsertedApexDegree.degree,
    ``FourColor.IntrinsicAssemblyConsumers.grow_link,
    ``FourColor.IntrinsicAssemblyConsumers.nested_count,
    ``FourColor.IntrinsicAssemblyConsumers.branched_count,
    ``FourColor.IntrinsicAssemblyConsumers.nested_colourable,
    ``FourColor.IntrinsicAssemblyConsumers.branched_colourable,
    ``FourColor.IntrinsicAssemblyConsumers.nested_cut,
    ``FourColor.IntrinsicAssemblyConsumers.branched_cut,
    ``FourColor.FourFoldFourColouring.reconstruct,
    ``FourColor.FourFoldParityDefects.even_reduced,
    ``FourColor.ParityPairReduction.reduction,
    ``FourColor.ParityPairReduction.four_colourable,
    ``FourColor.OddBipyramidReduction.legal,
    ``FourColor.OddBipyramidReduction.odd_family,
    ``FourColor.OddBipyramidReduction.outside_even_assemblies]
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
  logInfo m!"Intrinsic reduction and parity extension: {roots.length} roots; {all.toList.length} declarations."
