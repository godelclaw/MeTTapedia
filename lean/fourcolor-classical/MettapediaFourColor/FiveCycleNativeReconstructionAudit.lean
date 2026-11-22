import MettapediaFourColor.FiveCycleNativeReconstruction
import Lean.Util.CollectAxioms

/-! Audit the paired-cap geometry and conditional whole-source reconstruction. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.BirkhoffJointBoundary.joint,
    ``FourColor.BirkhoffFiveBasis.checked,
    ``FourColor.BirkhoffFiveBasis.pair_accept,
    ``FourColor.BirkhoffFiveBasis.cone_accept,
    ``FourColor.BirkhoffFiveBasis.fan_not_basis,
    ``FourColor.BirkhoffFiveJointColouring.supported,
    ``FourColor.BirkhoffFiveJointColouring.basis_witness,
    ``FourColor.BirkhoffFiveJointColouring.compatible,
    ``FourColor.PairHoleStar.flip_sphere,
    ``FourColor.PairHoleStar.four,
    ``FourColor.PairHoleStar.flip_minimum,
    ``FourColor.PairHoleStar.legal,
    ``FourColor.PairHoleStar.spherical,
    ``FourColor.PairHoleStar.darts,
    ``FourColor.PairHoleStar.paired,
    ``FourColor.PairHoleStar.preserved,
    ``FourColor.PairHoleStar.retainedColouring,
    ``FourColor.PairHoleStar.paired_colours,
    ``FourColor.FiveCyclePairOrder.orientations,
    ``FourColor.FiveCyclePairOrder.rebase,
    ``FourColor.FiveCyclePairOrder.nonadjacent,
    ``FourColor.FiveCyclePairFillings.endpoints,
    ``FourColor.FiveCyclePairFillings.spherical,
    ``FourColor.FiveCyclePairFillings.preserved,
    ``FourColor.FiveCyclePairFillings.darts,
    ``FourColor.FiveCyclePairFillings.strict_darts,
    ``FourColor.FiveCyclePairFillings.sourceColour,
    ``FourColor.FiveCyclePairFillings.paired_labels,
    ``FourColor.FiveCyclePairFillings.pair_equal,
    ``FourColor.FiveCycleNativeReconstruction.reconstruct]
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
    unless env.contains root do throwError m!"Missing joint pentagonal root: {root}"
    let mut todo := [root]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let name := todo.head!
      todo := todo.tail!
      if !seen.contains name then
        seen := seen.insert name
        all := all.insert name
        if forbidden.any (·.isPrefixOf name) then
          throwError m!"Forbidden joint pentagonal dependency in {root}: {name}"
        if let some declaration := env.find? name then
          todo := declaration.getUsedConstantsAsSet.toList ++ todo
    if root == ``FourColor.FiveCycleNativeReconstruction.reconstruct then
      for required in [``FourColor.BirkhoffJointBoundary.joint,
          ``FourColor.BirkhoffFiveJointColouring.compatible,
          ``FourColor.FiveCyclePairFillings.sourceColour,
          ``FourColor.FiveCyclePairFillings.pair_equal,
          ``FourColor.FiveCycleOrderedInterface.closed] do
        unless seen.contains required do
          throwError m!"Missing actual five-boundary dependency: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected joint pentagonal axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Joint pentagonal reconstruction: {roots.length} roots, \
    {all.toList.length} declarations, standard axioms only. The actual \
    paired-cap spheres preserve whole shore fields with strict darts; \
    their complete colourings and the cone fields supply one compatible \
    whole source colouring. Recursive admission and colourability of \
    those children remain separate."
