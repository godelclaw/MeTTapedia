import MettapediaFourColor.MidpointForced
import MettapediaFourColor.SphericalPatchAssembly
import Lean.Util.CollectAxioms

/-! Separate unconditional recognition and colouring from the two induction premises. -/
open Lean Elab Command
open FourColor MidpointSubdivision

private def originalCertificate : Name → Bool
  | .str stem "reducible" =>
    stem.toString.startsWith "FourColor.Bulk.Cfg" || stem.toString.startsWith "FourColor.Bulk.Hyb"
  | _ => false

run_cmd do
  let env ← getEnv
  let native := ``NativeTwoSeamContinuation.Smaller
  let source := ``NativeSourceReturnFrontier.SourceSmaller
  let forbidden := [`sorryAx, `Lean.ofReduceBool,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.TriangleChainComplete,
    `FourColor.Present, `FourColor.Reduce, `FourColor.Configurations,
    `FourColor.theConfigs, `FourColor.theRedpart, `FourColor.Discharge,
    `FourColor.theDrules, `FourColor.baseDrules, `FourColor.redpartSound_theRedpart,
    `FourColor.P2Replay62, `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `FourColor.Hypermap.MinimalCounterExample,
    `FourColor.GraphBackedVertexMinimalTaitCounterexample,
    `FourColor.checkCert_sound, `FourColor.check_reducible_valid,
    `FourColor.reducibility, `FourColor.reducible_all]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mustUse := [
    (``MidpointSeams.align, [``MidpointSeams.seam]),
    (``MidpointSeams.assembly_iff, [``MidpointSeams.seam, ``JointEdgeSwitch.integrates_iff]),
    (``SphericalPatchAssembly.assembly_iff, [``MidpointSeams.triangle, ``MidpointSeams.seam,
      ``NativeParallelFaceCut.two_sided,
      ``Mettapedia.GraphTheory.FourColor.RotationClosedEdgePotential.potential_difference]),
    (``recognition_iff, [``marks_iff, ``pattern_of_no_clash, ``pattern_of_closed]),
    (``short_iff, [``recognition_iff]),
    (``colourable_through_sixty_six, [``FiveSixEighteen.colourable,
      ``pattern_of_no_clash, ``vertex_count, ``MidpointSubdivision.lift]),
    (``no_star_alternative, [``short_iff, ``SphericalSixStarSupply.defects_twelve,
      ``vertex_count, ``colourable_of_small, ``MidpointSubdivision.lift]),
    (``remaining_or_colourable, [native, source, ``no_star_alternative,
      ``FiveSixSeventeen.supplied, ``FiveSixEighteen.residual_size])]
  let roots := mustUse.map Prod.fst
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
        if originalCertificate name || forbidden.any (·.isPrefixOf name) then
          throwError m!"Forbidden dependency in {root}: {name}"
        if let some declaration := env.find? name then
          todo := declaration.getUsedConstantsAsSet.toList ++ todo
    -- The order-18 proof constructs its induction hypotheses at smaller
    -- sizes internally. Its consumer must have no *open* continuation.
    if root != ``remaining_or_colourable then
      for premise in [``FiveSixJointInduction.CloseFewEars,
          ``FiveSixJointInduction.CloseSmallSources, ``FiveSixJointInduction.ContinueSmallSources,
          ``FiveSixSeventeen.Finish] do
        if seen.contains premise then
          throwError m!"Open continuation in {root}: {premise}"
    if root != ``remaining_or_colourable && root != ``colourable_through_sixty_six &&
        (seen.contains native || seen.contains source) then
      throwError m!"Unexpected induction premise in independent root {root}"
    if root == ``no_star_alternative && seen.contains ``FiveSixEighteen.colourable then
      throwError "The 42-vertex case should only need the small base"
    for (consumer,dependencies) in mustUse do
      if consumer == root then
        for dependency in dependencies do
          unless seen.contains dependency do
            throwError m!"Missing required dependency in {root}: {dependency}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
  logInfo m!"Forced corners and seams: {roots.length} roots, \
    {all.toList.length} declarations, standard axioms only."
