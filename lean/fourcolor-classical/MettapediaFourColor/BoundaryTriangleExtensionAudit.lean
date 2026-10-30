import MettapediaFourColor.BoundaryTriangleExtensionRepair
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
    (``BoundaryTriangleExtensionRepair.descend011_015,
      ``BoundaryTriangleExtensionRepair.reducible011, ``BoundaryTriangleExtensionInputs.valid011,
      ``BoundaryTriangleExtensionRepair.source011, ``BoundaryTriangleExtensionRepair.upper011_015,
      `FourColor.Bulk.Cfg014.reducible),
    (``BoundaryTriangleExtensionRepair.descend027_035,
      ``BoundaryTriangleExtensionRepair.reducible027, ``BoundaryTriangleExtensionInputs.valid027,
      ``BoundaryTriangleExtensionRepair.source027, ``BoundaryTriangleExtensionRepair.upper027_035,
      `FourColor.Bulk.Cfg034.reducible),
    (``BoundaryTriangleExtensionRepair.descend327_334,
      ``BoundaryTriangleExtensionRepair.reducible327, ``BoundaryTriangleExtensionInputs.valid327,
      ``BoundaryTriangleExtensionRepair.source327, ``BoundaryTriangleExtensionRepair.upper327_334,
      `FourColor.Bulk.Cfg333.reducible),
    (``BoundaryTriangleExtensionRepair.descend570_576,
      ``BoundaryTriangleExtensionRepair.reducible570, ``BoundaryTriangleExtensionInputs.valid570,
      ``BoundaryTriangleExtensionRepair.source570, ``BoundaryTriangleExtensionRepair.upper570_576,
      `FourColor.Bulk.Hyb575.reducible),
    (``BoundaryTriangleExtensionRepair.descend623_626,
      ``BoundaryTriangleExtensionRepair.reducible623, ``BoundaryTriangleExtensionInputs.valid623,
      ``BoundaryTriangleExtensionRepair.source623, ``BoundaryTriangleExtensionRepair.upper623_626,
      `FourColor.Bulk.Hyb625.reducible),
    (``BoundaryTriangleExtensionRepair.descend324_327,
      ``BoundaryTriangleExtensionRepair.reducible324, ``BoundaryTriangleExtensionInputs.valid324,
      ``BoundaryTriangleExtensionRepair.source324, ``BoundaryTriangleExtensionRepair.upper324_327,
      `FourColor.Bulk.Cfg333.reducible),
    (``BoundaryTriangleExtensionRepair.descend567_570,
      ``BoundaryTriangleExtensionRepair.reducible567, ``BoundaryTriangleExtensionInputs.valid567,
      ``BoundaryTriangleExtensionRepair.source567, ``BoundaryTriangleExtensionRepair.upper567_570,
      `FourColor.Bulk.Hyb575.reducible),
    (``BoundaryTriangleExtensionRepair.descend622_623,
      ``BoundaryTriangleExtensionRepair.reducible622, ``BoundaryTriangleExtensionInputs.valid622,
      ``BoundaryTriangleExtensionRepair.source622, ``BoundaryTriangleExtensionRepair.upper622_623,
      `FourColor.Bulk.Hyb625.reducible)]
  let forbidden := [`sorryAx,
    `Lean.ofReduceBool,
    `FourColor.fourColorTheorem,
    `FourColor.reducible_all,
    `FourColor.ClassicalAssembly.no_minimalCounterExample,
    `FourColor.FanDegreeComplete,
    `FourColor.BoundaryTriangleExtensionComplete,
    `FourColor.WheelRepairData,
    `FourColor.ExceptionalRepairData,
    `FourColor.Bulk.Cfg010,
    `FourColor.Bulk.Hyb010,
    `FourColor.Bulk.Cfg026,
    `FourColor.Bulk.Hyb026,
    `FourColor.Bulk.Cfg326,
    `FourColor.Bulk.Hyb326,
    `FourColor.Bulk.Cfg569,
    `FourColor.Bulk.Hyb569,
    `FourColor.Bulk.Cfg622,
    `FourColor.Bulk.Hyb622,
    `FourColor.Bulk.Cfg323,
    `FourColor.Bulk.Hyb323,
    `FourColor.Bulk.Cfg566,
    `FourColor.Bulk.Hyb566,
    `FourColor.Bulk.Cfg621,
    `FourColor.Bulk.Hyb621]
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
  unless bases.toList.length == 5 do
    throwError m!"Expected five retained bases; found {bases.toList}"
  logInfo m!"Boundary triangle extension: 8 structural roots, 8 repair roots; \
    {all.toList.length} declarations; 5 retained original bases, \
    zero lower original repairs; whole assignments and standard axioms."
