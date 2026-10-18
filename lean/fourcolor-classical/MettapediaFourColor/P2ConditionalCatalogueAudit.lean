import MettapediaFourColor.P2ConditionalCertificates
import Lean.Util.CollectAxioms

/-! # Exact repair-dependency audit of the conditional theorem -/

open Lean Elab Command FourColor

run_cmd do
  let env ← getEnv
  let root := ``P2ConditionalCatalogue.fourColorTheorem_of_P2
  let mut seen : NameSet := {}
  let mut todo := [root]
  while !todo.isEmpty do
    let name := todo.head!
    todo := todo.tail!
    if !seen.contains name then
      seen := seen.insert name
      if name == `FourColor.reducible_all ||
          name == `FourColor.fourColorTheorem_of_checks ||
          name == ``FourColor.redpartSound_theRedpart ||
          name == ``Lean.ofReduceBool || name == ``sorryAx ||
          name.toString.startsWith "FourColor.reducible_block_" ||
          name.toString.startsWith "FourColor.CompositionalComplete." then
        throwError m!"Forbidden full-proof dependency {name} in {root}"
      if let some info := env.find? name then
        todo := info.getUsedConstantsAsSet.toList ++ todo
  let repairNames := seen.toList.filter fun n => match n with
    | .str stem "reducible" =>
        stem.toString.startsWith "FourColor.Bulk.Cfg" ||
          stem.toString.startsWith "FourColor.Bulk.Hyb"
    | _ => false
  unless repairNames.length == 118 do
    throwError m!"Expected exactly 118 independent repair certificates; found {repairNames.length}"
  for n in repairNames do
    let .str _ code := n.getPrefix
      | throwError m!"Unrecognized repair certificate namespace {n}"
    let digits := code.toList.drop 3
    let some index := String.toNat? (String.ofList digits)
      | throwError m!"Unrecognized repair certificate {n}"
    unless P2ConditionalCatalogue.retainedIndices.contains index do
      throwError m!"Unretained configuration certificate {n}"
  for needed in [``P2Conditional.question_excluded, ``P2Conditional.quiz_excluded,
      ``P2ConditionalCatalogue.recognized_or_retained, ``FourColor.theQuizzes_eq,
      ``FourColor.exclude5, ``FourColor.exclude6, ``FourColor.exclude7,
      ``FourColor.exclude8, ``FourColor.exclude9, ``FourColor.exclude10,
      ``FourColor.exclude11] do
    unless seen.contains needed do
      throwError m!"Missing expected structural or coverage dependency {needed}"
  for ax in (← liftCoreM <| collectAxioms root) do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError m!"Unexpected axiom {ax} in {root}"
  logInfo "Conditional P2 theorem audited: exactly 118 independent classical \
    repair certificates; 515 omitted repair certificates are absent. \
    All 633 configuration-recognition entries and the original seven \
    presentations remain. P2 is an explicit unproved hypothesis. \
    Only the standard three axioms occur."
