import Mettapedia.GraphTheory.FourColor.AnnularLayerReduction
import Lean.Util.CollectAxioms

/-! Audit the chord-preserving annular reconstruction and its iteration.
The retained graph is arbitrary. Planarity, ambient recognition and a
native terminal witness are separate obligations.
-/

open Lean Elab Command
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let roots : List (Name × List Name) := [
    (``AnnularLayerReduction.reconstruct, []),
    (``AnnularLayerReduction.strict_decrease, []),
    (``AnnularLayerReduction.boundaryAt_injective, []),
    (``AnnularLayerReduction.boundaryAt_edges, []),
    (``AnnularLayerReduction.reconstruct_step,
      [``AnnularLayerReduction.reconstruct]),
    (``AnnularLayerReduction.reconstruct_twice,
      [``AnnularLayerReduction.reconstruct_step]),
    (``AnnularLayerReduction.reconstruct_many,
      [``AnnularLayerReduction.reconstruct_step]),
    (``AnnularLayerReduction.vertex_count, []),
    (``AnnularLayerReduction.step_strict_decrease,
      [``AnnularLayerReduction.vertex_count])]
  let forbidden : List Name := [
    `sorryAx, `Lean.ofReduceBool, `FourColor, `MettapediaFourColor,
    `Mettapedia.GraphTheory.Basic,
    `Mettapedia.GraphTheory.FourColor.CubicRotationByteCertificate,
    `Mettapedia.GraphTheory.FourColor.StoppedRowCommandConsumers]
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
  logInfo m!"Annular layer reconstruction: {roots.length} roots; \
    {inspected.toList.length} declarations in the combined dependency closure; \
    literal retained colours, two successive applications and strict vertex \
    descent checked; complete Four Colour and finite colour tables absent."
