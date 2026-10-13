import Mettapedia.GraphTheory.FourColor.KempeDefectFaceBalanceNative
import Lean.Util.CollectAxioms

/-! Audit facial defect counts and their complete literal incidence consumer.
The edge surplus is a necessary geometric constraint. It supplies no Kempe
repair, successful minimum selector or catalogue compression. -/

open Lean Elab Command Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let roots : List (Name × List Name) := [
    (``KempeDefectFaceBalance.orientation_at, []),
    (``KempeDefectFaceBalance.shared_facial_defect,
      [``KempeDefectCutLaw.cyclicOrientation_shared_edge]),
    (``KempeDefectFaceBalance.pentagon_count, []),
    (``KempeDefectFaceBalance.hexagon_count, []),
    (``KempeDefectFaceBalance.hexagon_positive,
      [``KempeDefectFaceBalance.hexagon_count]),
    (``KempeDefectFaceBalance.sum_face_degrees, []),
    (``KempeDefectFaceBalance.bounded_face_surplus, []),
    (``KempeDefectFaceBalanceNative.pentagon_slots, []),
    (``KempeDefectFaceBalanceNative.hexagon_slots, []),
    (``KempeDefectFaceBalanceNative.edge_has_two_faces, []),
    (``KempeDefectFaceBalanceNative.cycle_geometry,
      [``KempeDefectFaceBalance.shared_facial_defect,
       ``KempeDefectObservationNative.star_proper]),
    (``KempeDefectFaceBalanceNative.pentagon_degree,
      [``KempeDefectFaceBalance.pentagon_count,
       ``KempeDefectFaceBalanceNative.cycle_geometry]),
    (``KempeDefectFaceBalanceNative.hexagon_degree,
      [``KempeDefectFaceBalance.hexagon_count,
       ``KempeDefectFaceBalanceNative.cycle_geometry]),
    (``KempeDefectFaceBalanceNative.degree_sum,
      [``KempeDefectFaceBalance.sum_face_degrees,
       ``KempeDefectFaceBalanceNative.edge_has_two_faces]),
    (``KempeDefectFaceBalanceNative.bounded_edge_surplus,
      [``KempeDefectFaceBalance.bounded_face_surplus,
       ``KempeDefectFaceBalanceNative.pentagon_degree,
       ``KempeDefectFaceBalanceNative.hexagon_degree,
       ``KempeDefectFaceBalanceNative.degree_sum]),
    (``KempeDefectFaceBalanceNative.joint_edge_surplus,
      [``KempeDefectFaceBalanceNative.bounded_edge_surplus]),
    (``KempeDefectFaceBalanceNative.no_forest_edge_budget,
      [``KempeDefectFaceBalanceNative.joint_edge_surplus])]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let forbidden : List Name := [
    `sorryAx, `Lean.ofReduceBool, `FourColor, `MettapediaFourColor,
    `Mettapedia.GraphTheory.Basic,
    `Mettapedia.GraphTheory.FourColor.SourceReconstructionClassical,
    `Mettapedia.GraphTheory.FourColor.L0SignedCountObstruction]
  let mut all : NameSet := {}
  for (root, required) in roots do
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
        throwError m!"Missing geometric dependency in {root}: {name}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
  logInfo m!"Kempe facial balance: {roots.length} roots; {all.toList.length} declarations; \
    exact pentagonal and hexagonal counts, actual cyclic stars, complete double incidence \
    and universal edge surplus. No colouring table or successful repair theorem."
