import MettapediaFourColor.StripBoundaryProfile
import Lean.Util.CollectAxioms

namespace FourColor.StripBoundaryProfileAudit

open Lean Elab Command FourColor SimpleGraph

run_cmd do
  let env ← getEnv
  let contracts : List (Name × List Name) := [
    (``KempeBoundaryProfile.tag_some, []),
    (``KempeBoundaryProfile.mem_components, [``KempeBoundaryProfile.tag_some]),
    (``KempeBoundaryProfile.components_length, []),
    (``KempeBoundaryProfile.label_bound, [``KempeBoundaryProfile.mem_components]),
    (``KempeBoundaryProfile.label_exact, [``KempeBoundaryProfile.mem_components]),
    (``KempeBoundaryProfile.adjacent, [``KempeBoundaryProfile.connected_iff]),
    (``KempeBoundaryProfile.readback,
      [``KempeComponentChoices.component_readback, ``KempeBoundaryProfile.label_component]),
    (``KempeBoundaryProfile.physical, [``KempeComponentChoices.physical]),
    (``FacialBoundaryProfile.same_pair,
      [``FacialComponentBoundary.Collar.same_pair, ``KempeBoundaryProfile.connected_iff]),
    (``FacialBoundaryProfile.complementary,
      [``FacialComponentBoundary.Collar.complementary, ``KempeBoundaryProfile.connected_iff]),
    (``StripBoundaryProfile.labels_bounded, [``KempeBoundaryProfile.label_bound]),
    (``StripBoundaryProfile.ring_edges, []),
    (``StripBoundaryProfile.run_step,
      [``StripBoundaryProfile.ring_edges, ``KempeBoundaryProfile.adjacent]),
    (``StripBoundaryProfile.same_pair,
      [``FacialBoundaryProfile.same_pair, ``StripBoundaryCollar.planar]),
    (``StripBoundaryProfile.complementary,
      [``FacialBoundaryProfile.complementary, ``StripBoundaryCollar.planar]),
    (``StripBoundaryProfile.joint_phase,
      [``StripBoundaryOperations.joint_phase, ``KempeBoundaryProfile.readback])]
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
  let roots := contracts.length
  let declarations := all.toList.length
  logInfo m!"Finite boundary profile audit: {roots} roots; {declarations} declarations."

end FourColor.StripBoundaryProfileAudit
