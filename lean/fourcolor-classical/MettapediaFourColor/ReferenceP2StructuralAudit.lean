import MettapediaFourColor.ReferenceP2Structural
import Lean.Util.CollectAxioms

/-! Dependency audit of reference Birkhoff structure and the 62 exclusions.
The progress implication for the escaping exchange remains open. -/

open Lean Elab Command FourColor

run_cmd do
  let env ← getEnv
  let roots := [``ReferenceP2Structural.internal_six,
    ``ReferenceP2Structural.five_cut_pentagonal,
    ``ReferenceP2Structural.retained_quiz_right,
    ``ReferenceP2Structural.no_retained_quiz,
    ``ReferenceP2Structural.no_retained_mirror_quiz,
    ``ReferenceP2Structural.expanded_graphbacked,
    ``ReferenceP2Structural.expanded_internal_six,
    ``ReferenceP2Structural.expanded_six_cut_leaf]
  let closure := P2Replay62.dependencyGraph env roots
  let forbidden := [``P2Conditional.P2Law, ``P2Conditional.no_adjacent,
    `FourColor.fourColorTheorem, `FourColor.fourColorTheorem_of_checks,
    `FourColor.reducibility, `FourColor.reducible_all,
    `FourColor.P2Replay62.fourColorTheorem_of_P2,
    `FourColor.P2ConditionalCatalogue,
    `FourColor.redpartSound_theRedpart, `FourColor.theRedpart,
    `sorryAx, `Lean.ofReduceBool,
    `Mettapedia.GraphTheory.FourColor.WheelRepairData,
    `Mettapedia.GraphTheory.FourColor.ExceptionalRepairData]
  let mut repairs : List Nat := []
  for (name, _) in closure.toList do
    if forbidden.any (·.isPrefixOf name) ||
        name.toString.startsWith "FourColor.reducible_block_" then
      throwError m!"Forbidden structural dependency {name}"
    match name with
    | .str stem "reducible" =>
      if stem.toString.startsWith "FourColor.Bulk.Cfg" ||
          stem.toString.startsWith "FourColor.Bulk.Hyb" then
        let .str _ code := stem | throwError m!"Unknown repair name {name}"
        let some index := String.toNat? (String.ofList (code.toList.drop 3))
          | throwError m!"Unknown repair code {name}"
        unless P2Replay62.indices.contains index do
          throwError m!"Unretained repair used {name}"
        repairs := index :: repairs
    | _ => pure ()
  unless repairs.length == 62 do
    throwError m!"Expected exactly 62 repairs; found {repairs.length}"
  let geometryRoots := [``ReferenceP2Structural.internal_six,
    ``ReferenceP2Structural.five_cut_pentagonal,
    ``ReferenceP2Structural.expanded_graphbacked,
    ``ReferenceP2Structural.expanded_internal_six,
    ``ReferenceP2Structural.expanded_six_cut_leaf]
  for root in geometryRoots do
    let geometry := P2Replay62.dependencyGraph env [root]
    for (name, _) in geometry.toList do
      if name.toString.startsWith "FourColor.Bulk." then
        throwError m!"Geometric supply unexpectedly uses an original repair: {name}"
  let leafClosure := P2Replay62.dependencyGraph env [``ReferenceP2Structural.expanded_six_cut_leaf]
  unless leafClosure.contains
      ``Mettapedia.GraphTheory.FourColor.CyclicSixCutLeaf.six_cut_leaf do
    throwError "The actual-pair leaf consumer omits the six-to-five cut theorem"
  for root in roots do
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
  logInfo m!"Reference P2 structural supply: {roots.length} roots, \
    {closure.size} dependencies and exactly62 individual repairs; \
    standard axioms only. Birkhoff internal-six and all retained quiz \
    exclusions are supplied without P2 or a complete Four Colour theorem. \
    Escaping-exchange progress is not proved."
