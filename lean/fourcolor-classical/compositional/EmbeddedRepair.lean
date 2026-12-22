import Mettapedia.GraphTheory.FourColor.BoundaryTriangleSubdivisionAudit
import MettapediaFourColor.DiamondJointRepairAudit
import MettapediaFourColor.Config4Reconstruction
import MettapediaFourColor.GraphColoringBridge
import MettapediaFourColor.TriangleChainTransferAudit
import MettapediaFourColor.TriangleChainMinPlusAudit
import MettapediaFourColor.TriangleChainContractObstructionAudit
import Lean.Util.CollectAxioms

/-!
# From a coupled repair to an actual colouring of the ambient map

Check the route used in the embedded example, including the dependency on
the joint repair. The two general conclusions still take the catalogue
and the seven presentation hypotheses as arguments.
-/

open Lean Elab Command FourColor
open FourColor.Hypermap

run_cmd do
  let env ← getEnv
  let roots : List (Name × List Name) := [
    (``Config4Reconstruction.repair,
      [``DiamondJointRepair.reducible, ``DiamondJointRepair.contract_repair,
       ``EmbeddedReduction.routeWitness, ``EmbeddedReduction.reconstruct]),
    (``Config4Reconstruction.repair_history,
      [``DiamondInsertionGSLT.every_coloring, ``Config4Reconstruction.repair,
       ``EmbeddedReduction.reconstruct_history, ``EmbeddedReduction.chooseMatch_source,
       ``EmbeddedReduction.reconstruct_disk, ``EmbeddedReduction.reconstruct_remainder]),
    (``EmbeddedReduction.route_output, [``EmbeddedReduction.reconstruct]),
    (``EmbeddedReduction.reconstruct_disk, [``EmbeddedReduction.reconstruct]),
    (``EmbeddedReduction.reconstruct_remainder, [``EmbeddedReduction.reconstruct]),
    (``ClassicalAssembly.fourColorTheorem_of_checks, [``ClassicalAssembly.no_embedded_reduction]),
    (``SimpleGraphBridge.colorable_of_checks, [``ClassicalAssembly.no_embedded_reduction])]
  let forbidden := [`FourColor.Bulk, `FourColor.reducible_all, `FourColor.CompositionalComplete,
    `FourColor.TriangleChainComplete, `FourColor.fourColorTheorem]
  let mut all : NameSet := {}
  for (root, required) in roots do
    for ax in (← liftCoreM <| collectAxioms root) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"Unexpected axiom in {root}: {ax}"
    let mut seen : NameSet := {}
    let mut todo := [root]
    while !todo.isEmpty do
      let n := todo.head!
      todo := todo.tail!
      unless seen.contains n do
        if forbidden.any (·.isPrefixOf n) then
          throwError m!"Unexpected dependency in {root}: {n}"
        seen := seen.insert n
        all := all.insert n
        if let some d := env.find? n then
          todo := d.getUsedConstantsAsSet.toList ++ todo
    for n in required do
      unless seen.contains n do
        throwError m!"Missing dependency in {root}: {n}"
  logInfo m!"Embedded repair audit passed for {roots.length} roots and \
    {all.toList.length} declarations."
