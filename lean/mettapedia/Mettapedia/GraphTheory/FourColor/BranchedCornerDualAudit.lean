import Mettapedia.GraphTheory.FourColor.BranchedCornerDual
import Lean.Util.CollectAxioms

/-! Audit the literal incidence, ordered dual triangles and joint witness
transport. No exterior repair or occurrence-supply theorem is asserted.
-/

open Lean Elab Command Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let roots : List Name := [
    ``BranchedCornerDual.coords, ``BranchedCornerDual.coords_vertex,
    ``BranchedCornerDual.triangle_sides, ``BranchedCornerDual.triangle_adjacency,
    ``BranchedCornerDual.field_at_star, ``BranchedCornerDual.field_proper,
    ``BranchedCornerDual.field_word, ``BranchedCornerDual.originalDart_injective,
    ``BranchedCornerDual.original_vertex, ``BranchedCornerDual.restrict_proper,
    ``BranchedCornerDual.restrict_word]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let forbidden : List Name := [
    `FourColor, `MettapediaFourColor, `AutoBooks, `Lean.ofReduceBool, `sorryAx,
    `Mettapedia.GraphTheory.Basic,
    `Mettapedia.GraphTheory.FourColor.SourceReconstructionClassical]
  let mut inspected : NameSet := {}
  for root in roots do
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
    for name in seen.toList do
      if forbidden.any (·.isPrefixOf name) then
        throwError m!"Forbidden dependency in {root}: {name}"
    for name in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains name do
        throwError m!"Unexpected axiom in {root}: {name}"
  logInfo m!"Branched corner dual: {roots.length} roots; \
    {inspected.toList.length} declarations; literal triangles and ordered witness transport."
