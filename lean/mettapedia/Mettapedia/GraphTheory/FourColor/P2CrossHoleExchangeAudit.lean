import Mettapedia.GraphTheory.FourColor.P2CrossHoleNative
import Lean.Util.CollectAxioms

open Lean Meta Elab Command
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let roots : List (Name × List Name) := [
    (``P2CrossHoleExchange.selected_partner, []),
    (``P2CrossHoleExchange.scalar_plan, []),
    (``P2CrossHoleExchange.paired_region_iff,
      [``GoertzelV24PortTanglePhysicalKempeClosure.physicalMate_eq_iff_of_active]),
    (``P2CrossHoleExchange.actual_exchange,
      [``P2CrossHoleExchange.selected_partner, ``P2CrossHoleExchange.scalar_plan,
       ``P2CrossHoleExchange.paired_region_iff,
       ``GoertzelV24PortTanglePhysicalKempeClosure.physicalMate_involutive,
       ``GoertzelV24PortTangleCommonKempeWeb.component_kempeRegion]),
    (``P2CrossHoleNative.cubic, []),
    (``P2CrossHoleNative.darts_read_actual_incidence, []),
    (``P2CrossHoleNative.darts_read_retained_edges, []),
    (``P2CrossHoleNative.all_retained_edges_read, []),
    (``P2CrossHoleNative.original_vertices_exact, []),
    (``P2CrossHoleNative.exact_incidence, []),
    (``P2CrossHoleNative.current_proper,
      [``P2CrossHoleNative.darts_read_actual_incidence,
       ``P2CrossHoleNative.darts_read_retained_edges]),
    (``P2CrossHoleNative.current_word, [``P2DefectRelocation.c2_apply]),
    (``P2CrossHoleNative.actual_crossing, [``P2CrossHoleNative.crossing_steps]),
    (``P2CrossHoleNative.actual_mate,
      [``P2CrossHoleNative.actual_crossing, ``P2CrossHoleNative.cubic,
       ``P2CrossHoleNative.current_proper]),
    (``P2CrossHoleNative.selected_actual_relocation,
      [``P2CrossHoleExchange.actual_exchange, ``P2CrossHoleNative.actual_mate,
       ``P2CrossHoleNative.current_word])]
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
        if root == ``P2CrossHoleExchange.actual_exchange &&
            (`Mettapedia.GraphTheory.FourColor.P2DefectRelocation).isPrefixOf name then
          throwError m!"Concrete relocation input in uniform theorem: {name}"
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
  logInfo m!"P2 cross-hole selector: {roots.length} roots; {all.toList.length} declarations; \
    standard axioms only. The arbitrary finite exterior law switches one actual \
    current component and keeps an explicit within-old residual. The native \
    consumer supplies the current word and a cross-hole mate from literal \
    incidences. No original repair certificate or complete Four Colour theorem. \
    Universal site supply, alternative geometric recapping and strict descent remain open."
