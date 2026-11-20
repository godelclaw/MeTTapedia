import MettapediaFourColor.AnnularFacePassages
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.InnerBoundaryPassages.opposite_of_separated,
    ``FourColor.InnerBoundaryPassages.injective_of_reversed_repeats,
    ``FourColor.NativeAnnulusPassages.boundary_edge,
    ``FourColor.NativeAnnulusPassages.boundary_injective,
    ``FourColor.NativeAnnulusPassages.boundaryHom_injective,
    ``FourColor.AnnularFacePassages.boundary_injective]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.Bulk, `FourColor.Present,
    `FourColor.Configurations, `FourColor.theConfig, `FourColor.theRedpart,
    `FourColor.Discharge, `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.TriangleChainComplete,
    `FourColor.P2Replay62, `FourColor.WheelComplete, `FourColor.DiamondProfileData,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `FourColor.check_reducible_valid, `FourColor.Hypermap.MinimalCounterExample,
    `FourColor.MinimalExceptionalEmbedding, `FourColor.ReferenceEvenWheelExclusion]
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
    if root == ``FourColor.NativeAnnulusPassages.boundary_injective then
      for required in [``FourColor.InnerBoundaryPassages.opposite_of_separated,
        ``FourColor.InnerBoundaryPassages.injective_of_reversed_repeats,
        ``FourColor.EulerianDartGeometry.vertex_cycle] do
        unless seen.contains required do
          throwError m!"Missing actual passage dependency: {required}"
    if root == ``FourColor.AnnularFacePassages.boundary_injective then
      for required in [``FourColor.AnnularFacePassages.passages,
        ``FourColor.NativeAnnulusPassages.boundary_injective,
        ``FourColor.EulerianSphere.ofSimple] do
        unless seen.contains required do
          throwError m!"Missing source facial interpretation: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Inner boundary passages: {roots.length} roots; \
    {all.toList.length} declarations. Standard axioms only. Actual vertex \
    rotations, literal dart simplicity and source facial corners supply boundary injectivity. \
    Passage supply, chord exclusion and universal continuation remain separate."
