import Mettapedia.GraphTheory.FourColor.SharedCornerKempeGuard
import Lean.Util.CollectAxioms

/-! Audit the facial closing and persistent physical matching guard.
Universal repair and occurrence supply are separate obligations.
-/

open Lean Elab Command
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let roots : List (Name × List Name) := [
    (``SharedCornerKempeGuard.pentagonal_closing_corner, []),
    (``SharedCornerKempeGuard.corner_word_ne, []),
    (``SharedCornerKempeGuard.corner_connected, []),
    (``SharedCornerKempeGuard.corner_mates,
      [``SharedCornerKempeGuard.corner_connected,
       ``GoertzelV24PortTanglePhysicalKempeClosure.physicalMate_eq_iff_of_active]),
    (``SharedCornerKempeGuard.actual_rim, []),
    (``SharedCornerKempeGuard.actual_closing, []),
    (``SharedCornerKempeGuard.actual_return, []),
    (``SharedCornerKempeGuard.actual_target_corner,
      [``SharedCornerKempeGuard.pentagonal_closing_corner]),
    (``SharedCornerKempeGuard.actual_corner,
      [``SharedCornerKempeGuard.actual_target_corner,
       ``SharedCornerKempeGuard.seam_vertex]),
    (``SharedCornerKempeGuard.outside_cubic, []),
    (``SharedCornerKempeGuard.every_field_corner,
      [``SharedCornerKempeGuard.corner_word_ne,
       ``SharedCornerKempeGuard.actual_corner]),
    (``SharedCornerKempeGuard.every_field_mates,
      [``SharedCornerKempeGuard.corner_mates,
       ``SharedCornerKempeGuard.actual_corner])]
  let forbidden : List Name := [
    `FourColor, `MettapediaFourColor, `AutoBooks, `Lean.ofReduceBool, `sorryAx,
    `Mettapedia.GraphTheory.Basic,
    `Mettapedia.GraphTheory.FourColor.SourceReconstructionClassical]
  let mut inspected : NameSet := {}
  for (root,required) in roots do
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
  logInfo m!"Shared corner guard: {roots.length} roots; \
    {inspected.toList.length} declarations in the combined dependency closure; \
    facial closing and matching constraints hold for every proper field."
