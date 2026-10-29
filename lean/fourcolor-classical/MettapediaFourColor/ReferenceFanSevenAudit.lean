import MettapediaFourColor.R024FanRecognition
import Lean.Util.CollectAxioms

open Lean Elab Command FourColor

run_cmd do
  let env ← getEnv
  let contracts : List (Name × List Name) := [
    (``GraphRotationTransport.darts, []),
    (``GraphRotationTransport.pull, []),
    (``GraphRotationTransport.cyclic, [``Hypermap.sameCycle_relabel]),
    (``GraphRotationTransport.triangular, [``GraphRotationTransport.phi]),
    (``GraphRotationTransport.hypermap, []),
    (``GraphRotationTransport.sphere, [``TriangularRotationSphere.of_dart_count]),
    (``ReferenceFanSevenExclusion.rotation,
      [``GraphRotationTransport.pull, ``FanSevenMinimalModel.iso]),
    (``ReferenceFanSevenExclusion.middle,
      [``GraphRotationTransport.corner, ``MinimalExceptionalEmbedding.triangle_facial]),
    (``ReferenceFanSevenExclusion.hub_turns,
      [``GraphRotationTransport.corner, ``EvenWheelBoundaryReading.hub_corner]),
    (``ReferenceFanSevenExclusion.smaller,
      [``FanSevenGeometricRepair.smaller, ``ReferenceEvenWheelExclusion.dart_count,
        ``GraphRotationTransport.darts]),
    (``ReferenceFanSevenExclusion.reconstruct,
      [``FanSevenGeometricRepair.reconstruct, ``FanSevenMinimalModel.independent,
        ``FanSevenNativeRepair.repair, ``KempePaletteTransport.history]),
    (``ReferenceFanSevenExclusion.exclude,
      [``ReferenceFanSevenExclusion.smaller, ``ReferenceFanSevenExclusion.reconstruct,
        ``Hypermap.MinimalCounterExample.minimal, ``ActualDualContract.not_colorable]),
    (``R024FanQuiz.quiz_eq, []),
    (``R024FanQuiz.wheel, [``R024FanQuiz.observations]),
    (``R024FanRecognition.not_fit,
      [``R024FanQuiz.quiz_eq, ``R024FanQuiz.wheel, ``ReferenceWheelReading.petal_degree,
        ``ReferenceFanSevenExclusion.exclude])]
  let forbidden := [`sorryAx, `Lean.ofReduceBool,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.WheelComplete, `FourColor.SkeletonComplete,
    `FourColor.FanComplete, `FourColor.reducible_all, `FourColor.reducibility,
    `FourColor.coversRec, `FourColor.DiamondProfileData, `FourColor.WheelRepairData,
    `FourColor.ExceptionalRepairData, `FourColor.WheelSeedRepairData,
    `FourColor.FanMixedPairNative, `FourColor.FanAllMiddleNative,
    `FourColor.FanSevenQuotientNative, `FourColor.FanSevenGeometricConsumers,
    ``ReferenceJointWheelExclusion.exclude,
    ``FanMajorityBranch.repair, ``FanMajorityBranch.colourable_of_observation,
    ``FanMajorityBranch.colourable_of_planar_disk, ``FanSingleHatRepair.reconstruct]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut all : NameSet := {}
  for (root, required) in contracts do
    let mut todo := [root]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let name := todo.head!
      todo := todo.tail!
      if !seen.contains name then
        seen := seen.insert name
        all := all.insert name
        let certificate := match name with
          | .str stem "reducible" => stem.toString.startsWith "FourColor.Bulk.Cfg" ||
              stem.toString.startsWith "FourColor.Bulk.Hyb"
          | _ => false
        if certificate || forbidden.any (·.isPrefixOf name) then
          throwError m!"Forbidden dependency in {root}: {name}"
        if let some info := env.find? name then
          todo := info.getUsedConstantsAsSet.toList ++ todo
    for name in required do
      unless seen.contains name do
        throwError m!"Missing load-bearing dependency in {root}: {name}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Native reference fan: {contracts.length} roots; \
    {all.toList.length} declarations; original rotation and reference \
    minimality, actual planar smaller carrier, strict original darts, \
    physical shared-witness reconstruction, exact R024 quiz consumer, \
    zero original certificates or finite fixtures, standard axioms."
