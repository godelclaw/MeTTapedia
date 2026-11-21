import MettapediaFourColor.SourceCycleFaceFilling
import MettapediaFourColor.FlatStarConnection
import Lean.Util.CollectAxioms

/-! Dependency audit for source cycle fillings and local flat directions. -/

open Lean Elab Command
open Mettapedia.GraphTheory.FourColor.GoertzelV24WalkFaceParityCut

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.SourceExteriorFacePropagation.rotation_step,
    ``FourColor.SourceExteriorFacePropagation.same_vertex,
    ``FourColor.SourceExteriorFacePropagation.along_walk,
    ``FourColor.SourceExteriorFacePropagation.constant,
    ``FourColor.SourceCycleFaceFilling.exists_filling,
    ``FourColor.FlatStarConnection.around_bijective,
    ``FourColor.FlatStarConnection.indexAt_rotation,
    ``FourColor.FlatStarConnection.phase_rotation,
    ``FourColor.FlatStarConnection.connection_reverse,
    ``FourColor.FlatStarConnection.connection_face]
  let forbidden := [`sorryAx, `Lean.ofReduceBool,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.TriangleChainComplete,
    `FourColor.Bulk, `FourColor.Present, `FourColor.Configurations,
    `FourColor.theConfig, `FourColor.theRedpart, `FourColor.Discharge,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `FourColor.P2Replay62, `FourColor.Hypermap.MinimalCounterExample,
    `FourColor.ReferenceEvenWheelExclusion, `FourColor.ReferenceSixStarSupply,
    `FourColor.NativeTwoSeamContinuation.Smaller,
    `FourColor.NativeSourceReturnFrontier.SourceSmaller]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut all : NameSet := {}
  for root in roots do
    let some _ := env.find? root | throwError m!"Missing theorem: {root}"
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
    if root == ``FourColor.SourceCycleFaceFilling.exists_filling then
      for required in [``FourColor.SourceExteriorFacePropagation.constant,
          ``exists_orbitFaceLabeling_ne_alpha_iff_mem_edges_of_isTrail] do
        unless seen.contains required do
          throwError m!"Missing actual source filling dependency: {required}"
    if root == ``FourColor.FlatStarConnection.connection_face then
      unless seen.contains ``FourColor.FlatStarConnection.phase_rotation do
        throwError "Missing actual cyclic star rotation dependency"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Source flat geometry: {roots.length} roots; {all.toList.length} declarations. \
    Standard axioms only. Connected exterior supplies internal binary face fillings; \
    actual six-valent stars supply an antisymmetric locally flat connection. \
    Signed loop integration, a supplied lattice development and the perimeter \
    consumer remain open. No global colouring or induction closure is claimed."

#check FourColor.SourceCycleFaceFilling.exists_filling
#check FourColor.FlatStarConnection.connection_face
