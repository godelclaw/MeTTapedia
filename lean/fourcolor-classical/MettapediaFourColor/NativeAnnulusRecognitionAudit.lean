import MettapediaFourColor.NativeAnnulusRecognition
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.CyclicFacialRings.orbit_iff,
    ``FourColor.CyclicFacialRings.different_faces,
    ``FourColor.CyclicFacialRings.face_balance,
    ``FourColor.InducedAnnulusSeparation.not_connected,
    ``FourColor.InducedAnnulusSeparation.ring_reachable,
    ``FourColor.InducedAnnulusSeparation.every_vertex_reaches_ring,
    ``FourColor.InducedAnnulusSeparation.roots_separated,
    ``FourColor.InducedComponentRotation.vertex_step,
    ``FourColor.InducedComponentRotation.face_step,
    ``FourColor.InducedComponentRegion.closed,
    ``FourColor.InducedComponentRegion.componentIso,
    ``FourColor.InducedComponentRegion.connected,
    ``FourColor.InducedComponentRegion.degree,
    ``FourColor.InducedAnnularCaps.face_step,
    ``FourColor.InducedAnnularCaps.border_advance,
    ``FourColor.InducedAnnularCaps.outer_simple,
    ``FourColor.InducedAnnularCaps.other_not_member,
    ``FourColor.InducedAnnularCaps.inner_triangles,
    ``FourColor.InducedAnnularCaps.geometry,
    ``FourColor.InducedAnnularCaps.cap,
    ``FourColor.InducedAnnulusBudget.boundary_card,
    ``FourColor.InducedAnnulusBudget.kept_sum,
    ``FourColor.InducedAnnulusBudget.budget,
    ``FourColor.InducedAnnulusBudget.frontier,
    ``FourColor.NativeAnnulusRecognition.Reading.budget,
    ``FourColor.NativeAnnulusRecognition.Reading.disconnected,
    ``FourColor.NativeAnnulusRecognition.Reading.frontier,
    ``FourColor.NativeAnnulusRecognition.Reading.separated,
    ``FourColor.NativeAnnulusRecognition.Reading.minimum,
    ``FourColor.NativeAnnulusRecognition.Reading.cap,
    ``FourColor.NativeAnnulusRecognition.Reading.retained_covered,
    ``FourColor.NativeAnnulusRecognition.Reading.regions_disjoint,
    ``FourColor.NativeAnnulusRecognition.Reading.retained_edges]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.Bulk,
    `FourColor.Present, `FourColor.Configurations,
    `FourColor.theConfig, `FourColor.theRedpart, `FourColor.Discharge,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.TriangleChainComplete,
    `FourColor.P2Replay62, `FourColor.WheelComplete,
    `FourColor.DiamondProfileData, `FourColor.WheelRepairData,
    `FourColor.ExceptionalRepairData, `FourColor.check_reducible_valid,
    `FourColor.check_reducible_valid_num, `FourColor.check_reducible_valid_at,
    `FourColor.Hypermap.MinimalCounterExample,
    `FourColor.MinimalExceptionalEmbedding]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut all : NameSet := {}
  for root in roots do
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
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Native annulus recognition: {roots.length} roots; {all.toList.length} declarations."
