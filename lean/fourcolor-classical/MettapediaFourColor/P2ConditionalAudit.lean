import MettapediaFourColor.P2ConditionalKernel
import MettapediaFourColor.P2ConditionalQuestion
import Lean.Util.CollectAxioms

/-! # Proof-dependency audit for conditional adjacent-pentagon recognition -/

namespace FourColor.P2Conditional

/-- A seven-sided hub with two consecutive pentagonal spokes. -/
def consecutiveFivePart : Part :=
  .cons .pr55 .pr59 (.cons .pr55 .pr59 (Part.free 5))

theorem consecutive_checked : solver [] consecutiveFivePart = true := by
  decide +kernel

/-- The new recognition law closes this branch without any configuration
certificate, while the global presentation remains an independent obligation. -/
theorem consecutive_successful (law : P2Law) : Successful consecutiveFivePart := by
  exact succeed law [] (by simp) consecutive_checked (fun _ _ _ fit => fit)

/-- The same pair is recognized across the last/first-spoke seam. -/
def wrappedFivePart : Part :=
  .cons .pr55 .pr59 ((Part.free 5).cat (.cons .pr55 .pr59 .nil))

theorem wrapped_checked : solver [] wrappedFivePart = true := by
  decide +kernel

theorem wrapped_successful (law : P2Law) : Successful wrappedFivePart := by
  exact succeed law [] (by simp) wrapped_checked (fun _ _ _ fit => fit)

end FourColor.P2Conditional

open Lean Elab Command FourColor

run_cmd do
  let env ← getEnv
  let roots := [``P2Conditional.quiz_adjacent, ``P2Conditional.no_fit_addP2,
    ``P2Conditional.no_fit_retained, ``P2Conditional.solver_sound,
    ``P2Conditional.consecutive_successful, ``P2Conditional.wrapped_successful,
    ``P2Conditional.dscore1_le_five,
    ``P2Conditional.no_minimalCounterExample_of_checks,
    ``P2Conditional.fourColorTheorem_of_checks,
    ``P2Conditional.no_preembedded_pentagons, ``P2Conditional.kernelP2_of_realization,
    ``P2Conditional.kernelP2_cf001, ``P2Conditional.no_fit_cf001,
    ``P2Conditional.question_excluded, ``P2Conditional.quiz_excluded]
  let forbidden := [``FourColor.theConfigs, ``FourColor.theQuizTree,
    ``FourColor.theQuizTreeLit_eq, ``FourColor.redpartSound_theRedpart,
    ``FourColor.Reducibility, `FourColor.fourColorTheorem_of_checks,
    ``Lean.ofReduceBool, ``sorryAx]
  for root in roots do
    let mut seen : NameSet := {}
    let mut todo := [root]
    while !todo.isEmpty do
      let name := todo.head!
      todo := todo.tail!
      if !seen.contains name then
        seen := seen.insert name
        if forbidden.contains name ||
            name.toString.startsWith "FourColor.Bulk." ||
            name.toString.startsWith "FourColor.CompositionalComplete." then
          throwError m!"Forbidden dependency {name} in {root}"
        if let some info := env.find? name then
          todo := info.getUsedConstantsAsSet.toList ++ todo
    for ax in (← liftCoreM <| collectAxioms root) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"Unexpected axiom {ax} in {root}"
  logInfo "Conditional P2 recognition audit passed: fifteen roots, standard axioms, \
    no complete theorem and no full-catalogue reducibility dependency. \
    Two actual checker branches consume the law with zero retained configurations. \
    Four source-cap checks also consume zero retained configurations. \
    The universal P2 law and compressed coverage are not proved here."
