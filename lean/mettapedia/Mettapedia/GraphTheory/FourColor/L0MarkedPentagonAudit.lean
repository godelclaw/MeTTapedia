import Mettapedia.GraphTheory.FourColor.L0MarkedPentagonNative
import Lean.Util.CollectAxioms

/-! Audit actual two-face marked geometry, same-source colour supply,
native selection and literal rim reconstruction. Global branch supply is open. -/
open Lean Elab Command
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let roots : List (Name × List Name) := [
    (``VertexShoreKempeTransport.sourceView_proper,
      [``VertexShoreKempeTransport.originalEdge_injective_at_vertex]),
    (``L0MarkedPentagonPair.nonshared_separates,
      [``GoertzelV24CyclicFiveFaceIntersections.edge_eq_of_mem_distinct_orbitFace_pair_of_vertexRotation]),
    (``L0MarkedPentagonPair.perimeter_active,
      [``L0MarkedPentagonPair.perimeter_edge_at,
       ``L0MarkedPentagonPair.perimeter_not_shared,
       ``L0MarkedPentagonPair.nonshared_separates]),
    (``L0MarkedPentagonPair.alternating_of_marked_pair,
      [``L0MarkedPentagonPair.perimeter_active,
       ``L0MarkedPentagonPair.perimeter_adjacent]),
    (``L0MarkedPentagonPair.face_readings_of_marked_pair,
      [``L0MarkedPentagonPair.alternating_of_marked_pair]),
    (``L0MarkedPentagonNative.model_read,
      [``OpenTangleIsomorphism.sumCoordinate]),
    (``L0MarkedPentagonNative.ordered_source_read,
      [``L0WiredCapPath.ports_val]),
    (``L0MarkedPentagonNative.old_extension,
      [``L0MarkedPentagonNative.source_star,
       ``L0MarkedPentagonNative.path_halves,
       ``L0MarkedPentagonNative.ordered_source_read]),
    (``L0WiredCapNative.finish_ready,
      [``L0ShoreCompletion.native_guards,
       ``L0RimCoclosure.prefix_ready_repair]),
    (``L0MarkedPentagonNative.marked_pair_reaches_ready,
      [``L0MarkedPentagonPair.face_readings_of_marked_pair,
       ``L0WiredCapCyclicFiveExposure.face_geometry,
       ``VertexShoreKempeTransport.sourceView_proper,
       ``L0MarkedPentagonNative.cap_read,
       ``L0MarkedPentagonNative.old_extension,
       ``L0WiredCapNative.reaches_ready]),
    (``L0MarkedPentagonNative.marked_pair_rim_repair,
      [``L0MarkedPentagonNative.marked_pair_reaches_ready,
       ``L0WiredCapNative.finish_ready])]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let forbidden : List Name := [
    `sorryAx, `Lean.ofReduceBool, `FourColor, `MettapediaFourColor,
    `Mettapedia.GraphTheory.Basic,
    `Mettapedia.GraphTheory.FourColor.SourceReconstructionClassical,
    `Mettapedia.GraphTheory.FourColor.WheelRepairData,
    `Mettapedia.GraphTheory.FourColor.ExceptionalRepairData]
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
        throwError m!"Missing load-bearing dependency in {root}: {name}"
    for excluded in [``L0WiredCapTrace.face_geometry_internal_six,
        ``L0WiredCapTrace.seven_ports_leave,
        ``PartialCubicDartSeparation.Realization.unpaired_leaves_of_internalSix] do
      if seen.contains excluded then
        throwError m!"Stronger internal-six recognition dependency in {root}: {excluded}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
  logInfo m!"Marked pentagon native repair: {roots.length} roots; {all.toList.length} declarations; \
    actual marked two-face boundary supplies alternation and facial readings; original path \
    witnesses and complete native histories reconstruct the literal rim. \
    Other root placements and general classwise supply remain open."
