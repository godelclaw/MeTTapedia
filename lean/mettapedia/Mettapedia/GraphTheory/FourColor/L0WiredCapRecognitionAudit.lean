import Mettapedia.GraphTheory.FourColor.L0WiredCapSeparation
import Lean.Util.CollectAxioms

/-! Audit of the face-derived trace and exact small-cut alternative.
Repair tables and complete colouring endpoints are absent. -/
open Lean Elab Command
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let roots : List (Name × List Name) := [
    (``L0WiredCapTrace.pentagonal_closings, []),
    (``L0WiredCapTrace.closings_of_coloured_faces,
      [``L0ForcedCapFace.four_corner_wiring]),
    (``L0WiredCapTrace.realization, []),
    (``L0WiredCapTrace.vertex_injective_of_residual, []),
    (``L0WiredCapTrace.face_readings_supply_injective_trace,
      [``L0WiredCapTrace.closings_of_coloured_faces,
       ``L0WiredCapTrace.vertex_injective_of_residual]),
    (``PartialCubicDartSeparation.Realization.seven_ports_or_five_cut, []),
    (``L0WiredCapTrace.face_geometry_or_five_cut,
      [``L0WiredCapTrace.face_readings_supply_injective_trace,
       ``PartialCubicDartSeparation.Realization.seven_ports_or_five_cut]),
    (``L0WiredCapTrace.face_geometry_internal_six,
      [``L0WiredCapTrace.face_readings_supply_injective_trace,
       ``PartialCubicDartSeparation.Realization.unpaired_leaves_of_internalSix])]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let forbidden : List Name := [
    `sorryAx, `Lean.ofReduceBool, `FourColor, `MettapediaFourColor,
    `Mettapedia.GraphTheory.Basic,
    `Mettapedia.GraphTheory.FourColor.SourceReconstructionClassical,
    `Mettapedia.GraphTheory.FourColor.WheelRepairData,
    `Mettapedia.GraphTheory.FourColor.ExceptionalRepairData,
    `Mettapedia.GraphTheory.FourColor.L0WiredCapData]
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
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
  logInfo m!"Cap trace recognition: {roots.length} roots; {all.toList.length} declarations; \
    actual face-derived reversals, colour-aware vertex separation and exact cyclic-five \
    alternative checked. Ordered decomposition and native occurrence supply remain separate."
