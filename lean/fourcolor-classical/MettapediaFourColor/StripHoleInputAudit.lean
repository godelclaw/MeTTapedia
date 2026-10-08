import MettapediaFourColor.StripHoleSurgeryExample
import Lean.Util.CollectAxioms

namespace FourColor.StripHoleInputAudit

open Lean Elab Command FourColor

run_cmd do
  let env ← getEnv
  let contracts : List (Name × List Name) := [
    (``StripTriangleInput.supplied, [``StripPartialColouring.validExcept_of_source]),
    (``StripTriangleInput.prefix_nonempty, [``StripTriangleInput.supplied, ``StripTriangleBlocking.prefix_iff]),
    (``StripTriangleInput.proper, [``StripTriangleInput.boundary]),
    (``StripTriangleInput.closing_cases, [``StripTriangleInput.prefix_nonempty, ``StripTriangleBlocking.failure_cases]),
    (``StripHoleSurgeryExample.ambientPlanar, [``GraphTriangulationEuler.planar_iff_balance]),
    (``StripHoleSurgeryExample.smallerPlanar, [``GraphTriangulationEuler.planar_iff_balance]),
    (``StripHoleSurgeryExample.smaller_exact, [``StripHoleSurgeryExample.ambient, ``StripHoleSurgeryExample.smaller]),
    (``StripHoleSurgeryExample.retained_face_steps, [``StripHoleSurgeryExample.ambientFaceStep, ``StripHoleSurgeryExample.smallerFaceStep]),
    (``StripHoleSurgeryExample.source_cyclic, [``TriangleStripAnchors.input0099, ``StripHoleSurgeryExample.ambientStar]),
    (``StripHoleSurgeryExample.minimum_degree, [``StripHoleSurgeryExample.ambientRows]),
    (``StripHoleSurgeryExample.strict_vertices, []),
    (``StripHoleSurgeryExample.strict_darts, [``StripHoleSurgeryExample.ambientDarts, ``StripHoleSurgeryExample.smallerDarts]),
    (``StripHoleSurgeryExample.core_stars, [``StripHoleSurgeryExample.sourceHom]),
    (``StripHoleSurgeryExample.supplied_prefix, [``StripTriangleInput.prefix_nonempty, ``StripHoleSurgeryExample.retainedHom]),
    (``StripHoleSurgeryExample.initial_proper, [``StripHoleSurgeryExample.smaller]),
    (``StripHoleSurgeryExample.chain_checks, [``StripHoleSurgeryExample.deleted]),
    (``StripHoleSurgeryExample.history, [``SimpleGraph.KempeSeparatedChains.Certificate.step]),
    (``StripHoleSurgeryExample.history_length, [``StripHoleSurgeryExample.history]),
    (``StripHoleSurgeryExample.endpoint_agrees, [``StripHoleSurgeryExample.state3_values]),
    (``StripHoleSurgeryExample.final_valid, [``StripResponseSummary.ValidCore]),
    (``StripHoleSurgeryExample.selected, [``StripTriangleBlocking.unblocked_of_prefix]),
    (``StripHoleSurgeryExample.reconstructed, [``StripTriangleBlocking.reconstruct, ``StripHoleSurgeryExample.selected])]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.Bulk,
    `FourColor.fourColorTheorem, `FourColor.CompositionalComplete,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `FourColor.ResidualSeedRepairData, `FourColor.DiamondProfileData,
    `FourColor.StripSixJointRepair]
  let mut all : NameSet := {}
  for (root, required) in contracts do
    let mut todo := [root]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let name := todo.head!
      todo := todo.tail!
      if !seen.contains name then
        seen := seen.insert name
        all := all.insert name
        if forbidden.any (·.isPrefixOf name) then
          throwError m!"Forbidden dependency in {root}: {name}"
        if let some info := env.find? name then
          todo := info.getUsedConstantsAsSet.toList ++ todo
    for name in required do
      unless seen.contains name do
        throwError m!"Missing semantic dependency in {root}: {name}"
    for name in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains name do
        throwError m!"Unexpected axiom in {root}: {name}"
    logInfo m!"Audited {root}"
  logInfo m!"Induction input, literal hole surgery and three-switch reconstruction: {contracts.length} roots; {all.toList.length} declarations."

end FourColor.StripHoleInputAudit
