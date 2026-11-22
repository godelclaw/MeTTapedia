import MettapediaFourColor.TwoTipDistinctRecognition
import Lean.Util.CollectAxioms

/-! Audit the literal distinct-extra obstruction and its actual joint-model interpretation. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.TwoTipDistinctControl.sphere,
    ``FourColor.TwoTipDistinctControl.darts,
    ``FourColor.TwoTipDistinctControl.outside_profile,
    ``FourColor.TwoTipDistinctControl.rim_chordless,
    ``FourColor.TwoTipDistinctControl.distinct_extras,
    ``FourColor.TwoTipDistinctControl.no_induced_four_cycle,
    ``FourColor.TwoTipDistinctControl.five_cycle,
    ``FourColor.TwoTipDistinctRecognition.form,
    ``FourColor.TwoTipDistinctRecognition.first_hats,
    ``FourColor.TwoTipDistinctRecognition.second_hats,
    ``FourColor.TwoTipDistinctRecognition.model_distinct_extras,
    ``FourColor.TwoTipDistinctRecognition.not_model_independent,
    ``FourColor.TwoTipDistinctRecognition.no_independence_or_four_cut]
  let forbidden := [`sorryAx, `Lean.ofReduceBool,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.TriangleChainComplete,
    `FourColor.Present, `FourColor.Reduce, `FourColor.Configurations,
    `FourColor.theConfig, `FourColor.theRedpart, `FourColor.Discharge,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `FourColor.P2Replay62, `FourColor.Hypermap.MinimalCounterExample,
    `FourColor.checkCert_sound, `FourColor.check_reducible_valid,
    `FourColor.reducibility, `FourColor.reducible_all,
    `FourColor.NativeTwoSeamContinuation.Smaller,
    `FourColor.NativeSourceReturnFrontier.SourceSmaller]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut all : NameSet := {}
  for root in roots do
    unless env.contains root do throwError m!"Missing distinct-extra root: {root}"
    let mut todo := [root]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let name := todo.head!
      todo := todo.tail!
      if !seen.contains name then
        seen := seen.insert name
        all := all.insert name
        if forbidden.any (·.isPrefixOf name) then
          throwError m!"Forbidden distinct-extra dependency in {root}: {name}"
        if let some declaration := env.find? name then
          todo := declaration.getUsedConstantsAsSet.toList ++ todo
    if root == ``FourColor.TwoTipDistinctRecognition.no_independence_or_four_cut then
      for required in [``FourColor.TwoTipDistinctRecognition.form,
          ``FourColor.TwoTipDistinctRecognition.first_hats,
          ``FourColor.TwoTipDistinctRecognition.second_hats,
          ``FourColor.TwoTipDistinctControl.attachment_edge,
          ``FourColor.TwoTipDistinctControl.no_induced_four_cycle] do
        unless seen.contains required do
          throwError m!"Missing actual whole-model obstruction dependency: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected distinct-extra axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Distinct-extra obstruction: {roots.length} roots, {all.toList.length} \
    declarations, standard axioms only. The actual sphere has distinct tip \
    extras, an edge between canonical rigid hats, no induced four-cycle at \
    the hub and an actual induced five-cycle. Complete Four Colour existence, \
    original certificates, discharging and recursive colouring assumptions \
    are excluded. This refutes only the stated geometric dichotomy. Original \
    five/six source reachability and universal colouring closure remain open."
