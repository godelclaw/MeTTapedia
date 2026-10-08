import MettapediaFourColor.StripBoundaryOperations
import Lean.Util.CollectAxioms

namespace FourColor.StripBoundaryAudit

open Lean Elab Command FourColor SimpleGraph

run_cmd do
  let env ← getEnv
  let contracts : List (Name × List Name) := [
    (``FacialArcSeparation.no_crossing,
      [``Mettapedia.GraphTheory.FourColor.PrimalPathSeparation.labels_eq_of_disjoint_walk]),
    (``FacialComponentBoundary.component_walk, []),
    (``FacialComponentBoundary.Collar.paths,
      [``FacialArcSeparation.no_crossing, ``GraphSphericalEuler.balance]),
    (``FacialComponentBoundary.Collar.component_blocks,
      [``FacialComponentBoundary.component_walk, ``FacialComponentBoundary.Collar.paths]),
    (``FacialComponentBoundary.Collar.same_pair,
      [``FacialComponentBoundary.Collar.component_blocks]),
    (``FacialComponentBoundary.Collar.complementary,
      [``FacialComponentBoundary.Collar.component_blocks]),
    (``FacialComponentBoundary.Collar.connection_alternative,
      [``FacialComponentBoundary.Collar.complementary]),
    (``KempeComponentChoices.selected_closed, []),
    (``KempeComponentChoices.choose, [``KempeComponentChoices.selected_closed]),
    (``KempeComponentChoices.component_readback,
      [``KempeComponentChoices.selected_component]),
    (``KempeComponentChoices.physical,
      [``Coloring.mem_kempeClosure_of_pointwise_swap]),
    (``StripBoundaryCollar.planar, [``GraphTriangulationEuler.planar_iff_balance]),
    (``StripBoundaryCollar.collapsed_edges, []),
    (``StripBoundaryCollar.edges_realized, []),
    (``StripBoundaryCollar.exterior_adj, []),
    (``StripBoundaryCollar.same_pair, [``FacialComponentBoundary.Collar.same_pair]),
    (``StripBoundaryCollar.complementary, [``FacialComponentBoundary.Collar.complementary]),
    (``StripSpineActual.initial, [``StripSpinePreparation.initial]),
    (``StripSpineActual.lift_actual,
      [``StripSpinePreparation.lift, ``StripJointPrefixTransport.project_history]),
    (``StripSpineActual.component_phase,
      [``KempeComponentChoices.physical, ``StripSpineActual.lift_actual]),
    (``StripSpineActual.supplied_phase,
      [``StripSpineActual.initial, ``StripSpineActual.component_phase]),
    (``StripBoundaryOperations.connection_alternative,
      [``FacialComponentBoundary.Collar.connection_alternative, ``StripBoundaryCollar.planar]),
    (``StripBoundaryOperations.shared_port, [``KempeComponentChoices.component_readback]),
    (``StripBoundaryOperations.joint_phase,
      [``StripSpineActual.supplied_phase, ``StripJointPrefixTransport.source_witness,
       ``StripBoundaryOperations.aligned])]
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
  logInfo m!"Component geometry audit: {contracts.length} roots; {all.toList.length} declarations."

end FourColor.StripBoundaryAudit
