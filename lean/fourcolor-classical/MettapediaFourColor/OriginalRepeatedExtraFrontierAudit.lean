import MettapediaFourColor.OriginalTwoTipRepeatedExtraFrontier
import Lean.Util.CollectAxioms

/-! Audit complete original-source consumption of the repeated-extra continuation. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let root := ``FourColor.OriginalTwoTipRepeatedExtraFrontier.supplied
  let forbidden := [`sorryAx, `Lean.ofReduceBool,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.TriangleChainComplete,
    `FourColor.Present, `FourColor.Reduce, `FourColor.Configurations,
    `FourColor.theConfig, `FourColor.theRedpart, `FourColor.Discharge,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `FourColor.P2Replay62, `FourColor.Hypermap.MinimalCounterExample,
    `FourColor.checkCert_sound, `FourColor.check_reducible_valid,
    `FourColor.reducibility, `FourColor.reducible_all]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  unless env.contains root do throwError "Missing original repeated-extra frontier root"
  let mut todo := [root]
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let name := todo.head!
    todo := todo.tail!
    if !seen.contains name then
      seen := seen.insert name
      if forbidden.any (·.isPrefixOf name) then
        throwError m!"Forbidden original repeated-extra frontier dependency: {name}"
      if let some declaration := env.find? name then
        todo := declaration.getUsedConstantsAsSet.toList ++ todo
  for required in [``FourColor.OriginalTwoTipRecognition.supplied,
      ``FourColor.TwoTipRepeatedExtraContinuation.colourable,
      ``FourColor.FourCycleGeometricGluing.colourable,
      ``FourColor.NativeSimpleRealization.dartEquiv,
      ``FourColor.NativeTwoSeamContinuation.Smaller,
      ``FourColor.NativeSourceReturnFrontier.SourceSmaller] do
    unless seen.contains required do
      throwError m!"Missing actual strict original-source reconstruction: {required}"
  for axiomName in (← liftCoreM <| collectAxioms root) do
    unless allowed.contains axiomName do
      throwError m!"Unexpected original repeated-extra frontier axiom: {axiomName}"
  logInfo m!"Audited {root}: {seen.toList.length} declarations, standard axioms only. \
    The source-supplied recognized four-ear child is coloured when separated \
    tips share an extra. Faithful actual dart comparison and complete source \
    reconstruction remove that branch from the original-source frontier. \
    Both parent induction hypotheses remain explicit; small original bases, \
    adjacent or distinct-extra tips and mixed one-to-three-ear cases remain."
