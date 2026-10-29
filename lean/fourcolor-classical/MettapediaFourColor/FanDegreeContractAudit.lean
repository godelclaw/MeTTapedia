import MettapediaFourColor.FanDegreeContractRepair
import Lean.Util.CollectAxioms

/-!
# Audit the shared bounded fan degree step and its retained bases

Every pure-five member uses the same boundary-triangle law, exact native
contract and joint assignment bridge. Exactly four upper certificates
remain across the four displayed pairs; lower original certificates and
completed Four Colour endpoints are forbidden.
-/

open Lean Elab Command FourColor

private def degreeClosure (env : Environment) (root : Name) : NameSet := Id.run do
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
    (``FanDegreeContractRepair.descend024_026,
      ``FanDegreeContractRepair.reducible024, ``FanDegreeContractInputs.valid024,
      ``FanDegreeContractRepair.source024, ``FanDegreeContractRepair.upper024_026,
      `FourColor.Bulk.Cfg025.reducible),
    (``FanDegreeContractRepair.descend324_327,
      ``FanDegreeContractRepair.reducible324, ``FanDegreeContractInputs.valid324,
      ``FanDegreeContractRepair.source324, ``FanDegreeContractRepair.upper324_327,
      `FourColor.Bulk.Cfg326.reducible),
    (``FanDegreeContractRepair.descend567_570,
      ``FanDegreeContractRepair.reducible567, ``FanDegreeContractInputs.valid567,
      ``FanDegreeContractRepair.source567, ``FanDegreeContractRepair.upper567_570,
      `FourColor.Bulk.Cfg569.reducible),
    (``FanDegreeContractRepair.descend622_623,
      ``FanDegreeContractRepair.reducible622, ``FanDegreeContractInputs.valid622,
      ``FanDegreeContractRepair.source622, ``FanDegreeContractRepair.upper622_623,
      `FourColor.Bulk.Cfg622.reducible)]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.fourColorTheorem,
    `FourColor.Bulk.Cfg023, `FourColor.Bulk.Hyb023,
    `FourColor.Bulk.Cfg323, `FourColor.Bulk.Hyb323,
    `FourColor.Bulk.Cfg566, `FourColor.Bulk.Hyb566,
    `FourColor.Bulk.Cfg621, `FourColor.Bulk.Hyb621,
    `FourColor.ClassicalAssembly.no_minimalCounterExample, `FourColor.reducible_all,
    `FourColor.CompositionalComplete, `FourColor.WheelComplete,
    `FourColor.SkeletonComplete, `FourColor.FanComplete, `FourColor.FanDegreeComplete,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut all : NameSet := {}
  let mut bases : NameSet := {}
  for (descent,repair,valid,source,alignment,base) in pairs do
    for root in [descent,repair] do
      let seen := degreeClosure env root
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
  unless bases.toList.length == 4 do
    throwError m!"Expected four retained bases; found {bases.toList}"
  logInfo m!"Fan degree contract: 4 structural roots, 4 repair roots; \
    {all.toList.length} declarations; 4 retained original bases, \
    zero lower original repairs, exact native contracts and whole assignments; standard axioms."
