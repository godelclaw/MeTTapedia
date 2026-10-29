import MettapediaFourColor.FiveStarBatchExamples
import Lean.Util.CollectAxioms

open Lean Elab Command FourColor HoleBatchTransport FiveStarBatchExamples

run_cmd do
  let env ← getEnv
  let contracts : List (Name × List Name) := [
    (``Batch.switch, []), (``Batch.component_constant, []),
    (``Batch.physical, [``SimpleGraph.Coloring.mem_kempeClosure_of_pointwise_swap]),
    (``sourceBatch, [``cluster_edge]), (``source_unique, [``source_mem_of_adj]),
    (``correctionBatch, [``source_unique, ``correction_switch_pointwise]),
    (``batch_transport, [``correction_switch_pointwise]),
    (``correction_root, [``FacialComponentBoundary.component_walk, ``common_reachable]),
    (``correction_one_component, [``correction_root]),
    (``transport_at_most_one, [``correction_one_component]),
    (``five_attachment_clique, [``FacialHoleExchange.Star.ring]),
    (``five_transport, [``five_attachment_clique, ``transport_at_most_one]),
    (``five_transport_history, [``five_transport]),
    (``stripStar, []), (``fanStar, []),
    (``strip_transport, [``stripStar, ``five_transport_history, ``Batch.physical]),
    (``fan_transport, [``fanStar, ``five_transport_history, ``Batch.physical]),
    (``stripInput, []), (``stripBatch, []),
    (``strip_nonempty_correction, []),
    (``strip_requires_correction, [``correction_switch_pointwise]),
    (``strip_physical_witness, [``strip_transport]),
    (``HoleComponentSurgeryExample.not_one_correction, [])]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.Bulk,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.WheelComplete,
    `FourColor.SkeletonComplete, `FourColor.reducible,
    `FourColor.FacialHoleRoutingExamples,
    `FourColor.FacialHoleExamples.straight5, `FourColor.FacialHoleExamples.straight6,
    `FourColor.FacialHoleExamples.bent5, `FourColor.FacialHoleExamples.bent6,
    `FourColor.DiamondProfileData, `FourColor.WheelRepairData,
    `FourColor.ExceptionalRepairData]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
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
        throwError m!"Missing actual batch-transport dependency in {root}: {name}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Facial five-star batch transport: {contracts.length} roots; \
    {all.toList.length} declarations; actual shared batches, valid exchange, \
    at most one correction, zero original certificates, standard axioms."
