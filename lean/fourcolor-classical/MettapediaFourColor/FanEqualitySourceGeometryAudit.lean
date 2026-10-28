import MettapediaFourColor.FanEqualitySourceGeometry
import Lean.Util.CollectAxioms

/-!
# Audit of the fan equal-branch source obstruction

The physical source, shared complete field, exact quotients, spherical
rotations and strict dart comparisons are checked independently of all
original configuration repair certificates and the complete theorem.
-/

open Lean Elab Command FourColor FanEqualitySourceGeometry

run_cmd do
  let env ← getEnv
  let contracts : List (Name × List Name) := [
    (``GraphSphericalEdgeBound.three_cycles_le, []),
    (``GraphSphericalEdgeBound.face_two_ne, []),
    (``GraphSphericalEdgeBound.dart_budget,
      [``GraphSphericalEdgeBound.three_cycles_le, ``GraphSphericalEdgeBound.face_two_ne]),
    (``target_planar, []),
    (``auxiliary_planar, []),
    (``native_planar, []),
    (``released_planar, []),
    (``target_minimum_five, []),
    (``family_stars, []),
    (``sourceField, []),
    (``auxiliaryField, []),
    (``nativeColouring, []),
    (``directColouring, []),
    (``releasedColouring, []),
    (``fields_factor, []),
    (``source_equal_branch, []),
    (``source_not_target_colouring, [``source_equal_branch]),
    (``flip_exact, []),
    (``native_fibres, []),
    (``joint_fibres, []),
    (``control_fibres, []),
    (``native_quotient_exact, []),
    (``joint_quotient_exact, []),
    (``released_quotient_exact, []),
    (``control_quotient_exact, []),
    (``smaller_actual_darts, [``target_darts, ``native_darts, ``released_darts]),
    (``direct_is_one_edge_more, []),
    (``no_planar_joint_quotient,
      [``GraphSphericalEdgeBound.dart_budget, ``direct_darts,
       ``direct_connected, ``direct_other]),
    (``no_planar_control_quotient,
      [``GraphSphericalEdgeBound.dart_budget, ``control_darts,
       ``control_connected, ``control_other])]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.Bulk,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.WheelComplete,
    `FourColor.SkeletonComplete, `FourColor.reducible_all,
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
        throwError m!"Missing geometric dependency in {root}: {name}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Fan equality source: {contracts.length} roots; \
    {all.toList.length} declarations; zero original repair certificates, standard axioms."
