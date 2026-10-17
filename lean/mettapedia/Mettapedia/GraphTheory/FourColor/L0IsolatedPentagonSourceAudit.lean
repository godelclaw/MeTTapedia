import Mettapedia.GraphTheory.FourColor.L0IsolatedPentagonSource
import Lean.Util.CollectAxioms

/-! Audit the literal source geometry and nonvacuous canonical-field
obstruction. Native operation admission and the one-switch repair are
separately replayed program facts, not conclusions of this audit. -/

open Lean Elab Command
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let roots : List (Name × List Name) := [
    (``L0IsolatedPentagonSource.reading,[]),
    (``L0IsolatedPentagonSource.face_sizes,
      [``L0IsolatedPentagonSource.reading]),
    (``L0IsolatedPentagonSource.spherical,[]),
    (``L0IsolatedPentagonSource.fullerene,[]),
    (``L0IsolatedPentagonSource.no_adjacent_pentagons,
      [``L0IsolatedPentagonSource.face_sizes]),
    (``L0IsolatedPentagonSource.no_marked_pair_root,
      [``L0IsolatedPentagonSource.no_adjacent_pentagons]),
    (``L0IsolatedPentagonSource.sourceField,[]),
    (``L0IsolatedPentagonSource.canonical_word,[]),
    (``L0IsolatedPentagonSource.canonical_field_without_marked_source,
      [``L0IsolatedPentagonSource.no_marked_pair_root,
       ``L0IsolatedPentagonSource.canonical_word,
       ``L0CanonicalSourceField.first_profile_not_ready])]
  let allowed : List Name := [``propext,``Classical.choice,``Quot.sound]
  let forbidden : List Name := [
    `sorryAx,`Lean.ofReduceBool,`FourColor,`MettapediaFourColor,
    `Mettapedia.GraphTheory.Basic,
    `Mettapedia.GraphTheory.FourColor.SourceReconstructionClassical,
    `Mettapedia.GraphTheory.FourColor.WheelRepairData,
    `Mettapedia.GraphTheory.FourColor.ExceptionalRepairData,
    `Mettapedia.GraphTheory.FourColor.L0SignedCountObstruction]
  let mut all : NameSet := {}
  for (root,required) in roots do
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
  logInfo m!"Isolated-pentagon source: {roots.length} roots; {all.toList.length} declarations; \
    standard axioms only. Actual source faces, canonical proper path field and \
    absence of every adjacent-pentagon root; no universal L0 refutation."
