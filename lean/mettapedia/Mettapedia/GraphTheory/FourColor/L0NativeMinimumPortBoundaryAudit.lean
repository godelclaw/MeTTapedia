import Mettapedia.GraphTheory.FourColor.L0NativeMinimumPortBoundary
import Mettapedia.GraphTheory.FourColor.L0NativeMinimumFaceCyclesAudit
import Lean.Util.CollectAxioms

/-! Audit exact fixed-stub suppression, independently supplied common
port faces and canonical simple boundary cycles on both native shores.
No inward cut or successful colouring choice is assumed. -/

open Lean Elab Command
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let roots : List (Name × List Name) := [
    (``RetainedShoreFaceReturn.internalEquiv,[]),
    (``RetainedShoreFaceReturn.capped_alpha_eq_extension,[]),
    (``RetainedShoreFaceReturn.alpha_eq,[]),
    (``RetainedShoreFaceReturn.rho_return_eq,[``PermutationFirstReturnRestriction.nextHit_map]),
    (``RetainedShoreFaceReturn.face_return_eq,[``GoertzelV24RetainedRegionBoundaryOrder.nextHitPerm_mul_ofSubtype,``RetainedShoreFaceReturn.rho_return_eq,``RetainedShoreFaceReturn.alpha_eq]),
    (``RetainedShoreFaceReturn.same_face_iff,[``RetainedShoreFaceReturn.face_return_eq]),
    (``RetainedShoreFaceReturn.port_reaches_internal,[]),
    (``RetainedShoreFaceReturn.capped_ports_cofacial,[``OpenTangleVertexSideReturn.ports_cofacial_of_planarBond,``OpenTangleVertexSideReturn.face_perm]),
    (``RetainedShoreFaceReturn.port_boundary_cycle,[``RetainedShoreFaceReturn.same_face_iff,``RetainedShoreFaceReturn.port_reaches_internal,``RetainedShoreFaceReturn.capped_ports_cofacial,``InducedShoreRotation.rooted_cycle,``RotationSystemExactTransport.sameFace_iff]),
    (``RetainedShoreFaceReturn.cut_ports_nonempty,[]),
    (``L0NativeMinimumPortBoundary.minimum_port_boundaries,[``L0NativeCyclicShoreGeometry.minimum_bridge_free_shores,``RetainedShoreFaceReturn.cut_ports_nonempty,``RetainedShoreFaceReturn.port_boundary_cycle,``InducedShoreRotation.exists_outer_of_cycle,``RotationSystemExactTransport.mapClass])]

  let allowed : List Name := [``propext,``Classical.choice,``Quot.sound]
  let forbidden : List Name := [
    `Mettapedia.GraphTheory.FourColor.GoertzelV24TwoEdgeCutMinimality.GraphBackedVertexMinimalTaitCounterexample,
    `sorryAx,
    `Lean.ofReduceBool,
    `FourColor,
    `MettapediaFourColor,
    `Mettapedia.GraphTheory.Basic,
    `Mettapedia.GraphTheory.FourColor.SourceReconstructionClassical,
    `Mettapedia.GraphTheory.FourColor.WheelRepairData,
    `Mettapedia.GraphTheory.FourColor.ExceptionalRepairData,
    `Mettapedia.GraphTheory.FourColor.L0SignedCountObstruction]
  let mut all : NameSet := {}
  for (root,required) in roots do
    let mut seen : NameSet := {}
    let mut todo := [root]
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
        throwError m!"Missing load-bearing dependency in {root}: {name}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
  logInfo m!"Native minimum port boundaries: {roots.length} roots; \
    {all.toList.length} declarations; standard axioms only. Fixed-stub \
    suppression preserves the exact retained facial return. Every port \
    has an internal incidence at its original vertex. Independent native \
    geometry places all ports on one canonical simple induced-shore cycle, \
    on both sides of the same minimum, with ordered darts and full edge support. \
    No complete Four Colour theorem, noncolourable minimality, added \
    cofaciality, cyclic-five premise or large legacy table supplies the result. \
    Actual inward peeling and universal L0 selection remain open."
