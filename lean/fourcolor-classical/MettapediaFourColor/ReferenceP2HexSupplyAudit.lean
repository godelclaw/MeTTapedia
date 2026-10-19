import MettapediaFourColor.ReferenceP2HexSupply
import MettapediaFourColor.P2Replay62Base
import Lean.Util.CollectAxioms

/-! Dependency audit of the actual hexagonal-collar recognition law.
The generic law uses no original repair; its minimal-map consumer uses
only configurations 3, 6 and 20, all already in the retained set of 62. -/

open Lean Elab Command FourColor

run_cmd do
  let env ← getEnv
  let roots := [``ReferenceP2HexSupply.quiz3_exact,
    ``ReferenceP2HexSupply.quiz6_exact, ``ReferenceP2HexSupply.quiz20_exact,
    ``ReferenceP2HexSupply.fits3, ``ReferenceP2HexSupply.fits6,
    ``ReferenceP2HexSupply.fits20, ``ReferenceP2HexSupply.degree_shift,
    ``ReferenceP2HexSupply.degree_period, ``ReferenceP2HexSupply.pentagon_has_partner,
    ``ReferenceP2HexSupply.minimal_partner, ``ReferenceP2HexSupply.minimal_actual_site,
    ``ReferenceP2HexSupply.minimal_site_or_large, ``ReferenceP2HexSupply.minimal_hexagon_pair]
  let closure := P2Replay62.dependencyGraph env roots
  let forbidden := [`FourColor.P2Conditional.P2Law, `FourColor.P2Conditional.no_adjacent,
    `FourColor.fourColorTheorem, `FourColor.fourColorTheorem_of_checks,
    `FourColor.reducibility, `FourColor.reducible_all,
    `FourColor.P2Replay62.fourColorTheorem_of_P2,
    `FourColor.P2Replay62.indices_reducible,
    `FourColor.P2ConditionalCatalogue,
    `FourColor.redpartSound_theRedpart, `FourColor.theRedpart,
    `sorryAx, `Lean.ofReduceBool]
  let mut repairs : List Nat := []
  for (name, _) in closure.toList do
    if forbidden.any (·.isPrefixOf name) ||
        name.toString.startsWith "FourColor.reducible_block_" then
      throwError m!"Forbidden collar-supply dependency {name}"
    match name with
    | .str stem "reducible" =>
      if stem.toString.startsWith "FourColor.Bulk.Cfg" ||
          stem.toString.startsWith "FourColor.Bulk.Hyb" then
        let .str _ code := stem | throwError m!"Unknown repair name {name}"
        let some index := String.toNat? (String.ofList (code.toList.drop 3))
          | throwError m!"Unknown repair code {name}"
        unless [3, 6, 20].contains index && P2Replay62.indices.contains index do
          throwError m!"Unpermitted repair used {name}"
        repairs := index :: repairs
    | _ => pure ()
  unless repairs.length == 3 do
    throwError m!"Expected exactly three retained repairs; found {repairs.length}"
  let generic := P2Replay62.dependencyGraph env [``ReferenceP2HexSupply.pentagon_has_partner]
  for (name, _) in generic.toList do
    if name.toString.startsWith "FourColor.Bulk." then
      throwError m!"Generic collar geometry unexpectedly uses an original repair: {name}"
  for required in [``ReferenceP2HexSupply.fits3, ``ReferenceP2HexSupply.fits6,
      ``ReferenceP2HexSupply.fits20, ``P2Conditional.no_fit_reducible_quiz] do
    unless closure.contains required do
      throwError m!"Missing actual-map recognition dependency {required}"
  for root in roots do
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
  logInfo m!"Reference P2 collar supply: {roots.length} roots, \
    {closure.size} dependencies and exactly three permitted individual repairs; \
    standard axioms only. The generic cyclic recognition law uses no repair. \
    Marked-region location, compatible relocation and strict descent are not asserted."
