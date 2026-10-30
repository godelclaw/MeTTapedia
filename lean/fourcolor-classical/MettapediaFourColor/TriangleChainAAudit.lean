import MettapediaFourColor.TriangleChainARepair
import Lean.Util.CollectAxioms

/-!
# Audit whole-contract repair extensions

Every lower native contract is checked. Structural descents use no original
repair certificate; each completed repair reaches exactly its retained base.
The two-step fan chains preserve their selected contract at both operations.
-/

open Lean Elab Command FourColor

private def extensionClosure (env : Environment) (root : Name) : NameSet := Id.run do
  let mut todo := [root]
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let name := todo.head!
    todo := todo.tail!
    if !seen.contains name then
      seen := seen.insert name
      if let some info := env.find? name then
        todo := info.getUsedConstantsAsSet.toList ++ todo
  return seen

run_cmd do
  let env ← getEnv
  let pairs : List (Name × Name × Name × Name × Name × Name) := [
    (``TriangleChainARepair.descend097_218,
      ``TriangleChainARepair.reducible097, ``TriangleChainAInputs.valid097,
      ``TriangleChainARepair.source097, ``TriangleChainARepair.upper097_218,
      `FourColor.Bulk.Cfg217.reducible),
    (``TriangleChainARepair.descend098_218,
      ``TriangleChainARepair.reducible098, ``TriangleChainAInputs.valid098,
      ``TriangleChainARepair.source098, ``TriangleChainARepair.upper098_218,
      `FourColor.Bulk.Cfg217.reducible),
    (``TriangleChainARepair.descend179_218,
      ``TriangleChainARepair.reducible179, ``TriangleChainAInputs.valid179,
      ``TriangleChainARepair.source179, ``TriangleChainARepair.upper179_218,
      `FourColor.Bulk.Cfg217.reducible),
    (``TriangleChainARepair.descend029_040,
      ``TriangleChainARepair.reducible029, ``TriangleChainAInputs.valid029,
      ``TriangleChainARepair.source029, ``TriangleChainARepair.upper029_040,
      `FourColor.Bulk.Cfg039.reducible),
    (``TriangleChainARepair.descend117_135,
      ``TriangleChainARepair.reducible117, ``TriangleChainAInputs.valid117,
      ``TriangleChainARepair.source117, ``TriangleChainARepair.upper117_135,
      `FourColor.Bulk.Cfg134.reducible),
    (``TriangleChainARepair.descend267_284,
      ``TriangleChainARepair.reducible267, ``TriangleChainAInputs.valid267,
      ``TriangleChainARepair.source267, ``TriangleChainARepair.upper267_284,
      `FourColor.Bulk.Cfg283.reducible),
    (``TriangleChainARepair.descend406_438,
      ``TriangleChainARepair.reducible406, ``TriangleChainAInputs.valid406,
      ``TriangleChainARepair.source406, ``TriangleChainARepair.upper406_438,
      `FourColor.Bulk.Cfg437.reducible),
    (``TriangleChainARepair.descend624_625,
      ``TriangleChainARepair.reducible624, ``TriangleChainAInputs.valid624,
      ``TriangleChainARepair.source624, ``TriangleChainARepair.upper624_625,
      `FourColor.Bulk.Cfg624.reducible)]
  let forbidden := [`sorryAx,
    `Lean.ofReduceBool,
    `FourColor.fourColorTheorem,
    `FourColor.reducible_all,
    `FourColor.ClassicalAssembly.no_minimalCounterExample,
    `FourColor.FanDegreeComplete,
    `FourColor.BoundaryTriangleExtensionComplete,
    `FourColor.TriangleChainComplete,
    `FourColor.WheelRepairData,
    `FourColor.ExceptionalRepairData,
    `FourColor.Bulk.Cfg010,
    `FourColor.Bulk.Hyb010,
    `FourColor.Bulk.Cfg019,
    `FourColor.Bulk.Hyb019,
    `FourColor.Bulk.Cfg026,
    `FourColor.Bulk.Hyb026,
    `FourColor.Bulk.Cfg028,
    `FourColor.Bulk.Hyb028,
    `FourColor.Bulk.Cfg029,
    `FourColor.Bulk.Hyb029,
    `FourColor.Bulk.Cfg032,
    `FourColor.Bulk.Hyb032,
    `FourColor.Bulk.Cfg035,
    `FourColor.Bulk.Hyb035,
    `FourColor.Bulk.Cfg036,
    `FourColor.Bulk.Hyb036,
    `FourColor.Bulk.Cfg040,
    `FourColor.Bulk.Hyb040,
    `FourColor.Bulk.Cfg042,
    `FourColor.Bulk.Hyb042,
    `FourColor.Bulk.Cfg047,
    `FourColor.Bulk.Hyb047,
    `FourColor.Bulk.Cfg096,
    `FourColor.Bulk.Hyb096,
    `FourColor.Bulk.Cfg097,
    `FourColor.Bulk.Hyb097,
    `FourColor.Bulk.Cfg113,
    `FourColor.Bulk.Hyb113,
    `FourColor.Bulk.Cfg114,
    `FourColor.Bulk.Hyb114,
    `FourColor.Bulk.Cfg116,
    `FourColor.Bulk.Hyb116,
    `FourColor.Bulk.Cfg127,
    `FourColor.Bulk.Hyb127,
    `FourColor.Bulk.Cfg130,
    `FourColor.Bulk.Hyb130,
    `FourColor.Bulk.Cfg131,
    `FourColor.Bulk.Hyb131,
    `FourColor.Bulk.Cfg165,
    `FourColor.Bulk.Hyb165,
    `FourColor.Bulk.Cfg173,
    `FourColor.Bulk.Hyb173,
    `FourColor.Bulk.Cfg178,
    `FourColor.Bulk.Hyb178,
    `FourColor.Bulk.Cfg205,
    `FourColor.Bulk.Hyb205,
    `FourColor.Bulk.Cfg241,
    `FourColor.Bulk.Hyb241,
    `FourColor.Bulk.Cfg266,
    `FourColor.Bulk.Hyb266,
    `FourColor.Bulk.Cfg267,
    `FourColor.Bulk.Hyb267,
    `FourColor.Bulk.Cfg268,
    `FourColor.Bulk.Hyb268,
    `FourColor.Bulk.Cfg275,
    `FourColor.Bulk.Hyb275,
    `FourColor.Bulk.Cfg325,
    `FourColor.Bulk.Hyb325,
    `FourColor.Bulk.Cfg326,
    `FourColor.Bulk.Hyb326,
    `FourColor.Bulk.Cfg330,
    `FourColor.Bulk.Hyb330,
    `FourColor.Bulk.Cfg331,
    `FourColor.Bulk.Hyb331,
    `FourColor.Bulk.Cfg332,
    `FourColor.Bulk.Hyb332,
    `FourColor.Bulk.Cfg340,
    `FourColor.Bulk.Hyb340,
    `FourColor.Bulk.Cfg350,
    `FourColor.Bulk.Hyb350,
    `FourColor.Bulk.Cfg351,
    `FourColor.Bulk.Hyb351,
    `FourColor.Bulk.Cfg352,
    `FourColor.Bulk.Hyb352,
    `FourColor.Bulk.Cfg359,
    `FourColor.Bulk.Hyb359,
    `FourColor.Bulk.Cfg382,
    `FourColor.Bulk.Hyb382,
    `FourColor.Bulk.Cfg384,
    `FourColor.Bulk.Hyb384,
    `FourColor.Bulk.Cfg405,
    `FourColor.Bulk.Hyb405,
    `FourColor.Bulk.Cfg406,
    `FourColor.Bulk.Hyb406,
    `FourColor.Bulk.Cfg408,
    `FourColor.Bulk.Hyb408,
    `FourColor.Bulk.Cfg418,
    `FourColor.Bulk.Hyb418,
    `FourColor.Bulk.Cfg475,
    `FourColor.Bulk.Hyb475,
    `FourColor.Bulk.Cfg482,
    `FourColor.Bulk.Hyb482,
    `FourColor.Bulk.Cfg524,
    `FourColor.Bulk.Hyb524,
    `FourColor.Bulk.Cfg528,
    `FourColor.Bulk.Hyb528,
    `FourColor.Bulk.Cfg558,
    `FourColor.Bulk.Hyb558,
    `FourColor.Bulk.Cfg569,
    `FourColor.Bulk.Hyb569,
    `FourColor.Bulk.Cfg570,
    `FourColor.Bulk.Hyb570,
    `FourColor.Bulk.Cfg582,
    `FourColor.Bulk.Hyb582,
    `FourColor.Bulk.Cfg593,
    `FourColor.Bulk.Hyb593,
    `FourColor.Bulk.Cfg605,
    `FourColor.Bulk.Hyb605,
    `FourColor.Bulk.Cfg622,
    `FourColor.Bulk.Hyb622,
    `FourColor.Bulk.Cfg623,
    `FourColor.Bulk.Hyb623,
    `FourColor.Bulk.Cfg628,
    `FourColor.Bulk.Hyb628]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut all : NameSet := {}
  let mut bases : NameSet := {}
  for (descent,repair,valid,source,alignment,base) in pairs do
    for root in [descent,repair] do
      let seen := extensionClosure env root
      for name in seen.toList do
        all := all.insert name
        if forbidden.any (·.isPrefixOf name) then
          throwError m!"Forbidden dependency in {root}: {name}"
      let originals := seen.toList.filter fun name => match name with
        | .str stem "reducible" => stem.toString.startsWith "FourColor.Bulk.Cfg" ||
            stem.toString.startsWith "FourColor.Bulk.Hyb"
        | _ => false
      if root == descent then
        unless originals.isEmpty do
          throwError m!"The structural degree step uses original certificates: {root}; {originals}"
        for required in [``BoundaryTriangleContractRepair.descent,
            ``BoundaryTriangleContractRepair.transport, alignment] do
          unless seen.contains required do
            throwError m!"Missing structural step in {root}: {required}"
      else
        unless originals == [base] do
          throwError m!"Wrong retained base in {root}: {originals}; expected {base}"
        bases := bases.insert base
        for required in [descent,valid,source,alignment,
            ``ConfigurationContractRepair.assignmentEquiv] do
          unless seen.contains required do
            throwError m!"Missing native assignment or contract in {root}: {required}"
      for axiomName in (← liftCoreM <| collectAxioms root) do
        unless allowed.contains axiomName do
          throwError m!"Unexpected axiom in {root}: {axiomName}"
      logInfo m!"Audited {root}"
  unless bases.toList.length == 6 do
    throwError m!"Expected 6 retained bases; found {bases.toList}"
  logInfo m!"TriangleChainA: 8 structural roots, 8 repair roots; \
    {all.toList.length} declarations; 6 retained original bases, \
    zero target original repairs; whole assignments and standard axioms."
