import Mettapedia.GraphTheory.FourColor.FullereneB03Geometry
import Lean.Util.CollectAxioms

/-! Audit the literal B₀,₃ geometry and strict replacement. Colouring
repair, pentagon/hexagon closure and occurrence supply remain separate. -/

open Lean Elab Command
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let roots : List (Name × List Name) := [
    (``FullereneB03Geometry.small_return, [``FullereneB03Geometry.small_arc]),
    (``FullereneB03Geometry.large_return, [``FullereneB03Geometry.large_arc]),
    (``FullereneB03Geometry.same_return,
      [``FullereneB03Geometry.small_return, ``FullereneB03Geometry.large_return]),
    (``FullereneB03Geometry.two_shortened_arcs, []),
    (``FullereneB03Geometry.same_mass,
      [``FullereneB03Geometry.small_faces, ``FullereneB03Geometry.large_faces]),
    (``FullereneB03Geometry.small_cubic, []),
    (``FullereneB03Geometry.small_cyclic, []),
    (``FullereneB03Geometry.small_connected, [``FullereneB03Geometry.small_step]),
    (``FullereneB03Geometry.small_ports_surjective, []),
    (``FullereneB03Geometry.smaller_geometry,
      [``OpenTangleReplacementClass.mapClass,
       ``FullereneB03Geometry.same_return, ``FullereneB03Geometry.same_mass,
       ``FullereneB03Geometry.small_connected])]
  let forbidden : List Name := [
    `sorryAx, `Lean.ofReduceBool, `FourColor, `MettapediaFourColor,
    `Mettapedia.GraphTheory.FourColor.RefinedTerminalPalette,
    `Mettapedia.GraphTheory.FourColor.GoertzelV24FiveTubeExclusion,
    `Mettapedia.GraphTheory.FourColor.ZigzagRing.five_tube_normalize,
    `Mettapedia.GraphTheory.FourColor.ZigzagRing.tube_support_eq,
    `Mettapedia.GraphTheory.FourColor.ZigzagRing.full_transfer_after_word_bound]
  let mut inspected : NameSet := {}
  for (root, required) in roots do
    let mut seen : NameSet := {}
    let mut todo := [root]
    while !todo.isEmpty do
      let name := todo.head!
      todo := todo.tail!
      if !seen.contains name then
        seen := seen.insert name
        inspected := inspected.insert name
        if let some info := env.find? name then
          todo := info.getUsedConstantsAsSet.toList ++ todo
    for name in required do
      unless seen.contains name do
        throwError m!"Required dependency {name} is absent from {root}"
    for name in seen.toList do
      if forbidden.any (·.isPrefixOf name) then
        throwError m!"Forbidden dependency in {root}: {name}"
    let axioms ← liftCoreM <| collectAxioms root
    for name in axioms do
      unless allowed.contains name do
        throwError m!"Unexpected axiom in {root}: {name}"
    logInfo m!"Audited {root}: {axioms.toList}"
  logInfo m!"B03 replacement geometry: {roots.length} roots; \
    {inspected.toList.length} declarations; no complete Four Colour theorem."
