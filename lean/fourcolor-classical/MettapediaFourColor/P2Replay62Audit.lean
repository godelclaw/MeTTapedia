import MettapediaFourColor.P2Replay62Complete
import Lean.Util.CollectAxioms

/-! # Exact dependency audit of the conditional 62-certificate endpoint -/

open Lean Elab Command FourColor

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000 in
-- Audit complete proof bodies, including the freshly checked presentations.
run_cmd do
  let env ← getEnv
  let root := ``P2Replay62.fourColorTheorem_of_P2
  let closure := P2Replay62.dependencyGraph env [root]
  let originals := [``FourColor.exclude5, ``FourColor.exclude6, ``FourColor.exclude7,
    ``FourColor.exclude8, ``FourColor.exclude9, ``FourColor.exclude10, ``FourColor.exclude11]
  let changed := P2Replay62.changedConstants (P2Replay62.dependencyGraph env originals)
  for (name, _) in closure.toList do
    let text := name.toString
    if changed.contains name || [``FourColor.theRedpart,
        ``FourColor.redpartSound_theRedpart, `FourColor.reducible_all, `FourColor.reducibility,
        `FourColor.fourColorTheorem, `FourColor.fourColorTheorem_of_checks,
        ``Lean.ofReduceBool, ``sorryAx].contains name ||
        text.startsWith "FourColor.reducible_block_" ||
        text.startsWith "FourColor.CompositionalComplete." ||
        text.startsWith "FourColor.P2ConditionalCatalogue." then
      throwError m!"Forbidden original proof dependency {name}"
  let isRepair := fun (name : Name) => match name with
    | .str stem "reducible" => stem.toString.startsWith "FourColor.Bulk.Cfg" ||
        stem.toString.startsWith "FourColor.Bulk.Hyb"
    | _ => false
  let repairs := closure.toList.map Prod.fst |>.filter isRepair
  let importedRepairs := env.constants.toList.map Prod.fst |>.filter isRepair
  let unusedRepairs := importedRepairs.filter fun name => !closure.contains name
  unless repairs.length == 62 do
    throwError m!"Expected exactly 62 repair certificates, found {repairs.length}"
  let mut actual : List Nat := []
  for name in repairs do
    let .str _ code := name.getPrefix
      | throwError m!"Unknown repair certificate {name}"
    let some index := String.toNat? (String.ofList (code.toList.drop 3))
      | throwError m!"Unknown repair certificate {name}"
    unless P2Replay62.indices.contains index do
      throwError m!"Unretained repair certificate {name}"
    actual := index :: actual
  for index in P2Replay62.indices do
    unless actual.contains index do throwError m!"Missing retained certificate {index}"
  let members := closure.toList.filter fun (name, _) => match name with
    | .str stem short => stem == `FourColor.P2Replay62.Replayed.FourColor &&
        ["c5_", "c6_", "c7_", "c8_", "c9_", "c10_", "c11_"].any
          (fun tag : String => short.startsWith tag)
    | _ => false
  for needed in [``P2Conditional.solver_sound, ``P2Conditional.fourColorTheorem_of_checks,
      ``P2Replay62.preparedTree_eq, ``P2Replay62.checker_eq_solver,
      ``P2Replay62.Replayed.FourColor.exclude5, ``P2Replay62.Replayed.FourColor.exclude6,
      ``P2Replay62.Replayed.FourColor.exclude7, ``P2Replay62.Replayed.FourColor.exclude8,
      ``P2Replay62.Replayed.FourColor.exclude9, ``P2Replay62.Replayed.FourColor.exclude10,
      ``P2Replay62.Replayed.FourColor.exclude11] do
    unless closure.contains needed do
      throwError m!"Missing checked structural dependency {needed}"
  let axioms ← liftCoreM <| collectAxioms root
  for axiomName in axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
      throwError m!"Unexpected axiom {axiomName}"
  logInfo m!"Conditional Four Colour endpoint audited: exactly 62 independent original \
    repair certificates, {members.length} fresh member checks and seven solver presentations, \
    no original checker-dependent facts or complete-proof shortcut. \
    P2 remains an explicit hypothesis. Axioms: {axioms}"
  logInfo m!"Imported certificate bodies: {importedRepairs.length}; \
    unused by this endpoint: {unusedRepairs.length}. \
    Checker inputs: 62 configuration quizzes and seven P2 quizzes, with ordinary \
    symmetry and rotation storage; the 633-entry source catalogue is still imported."
