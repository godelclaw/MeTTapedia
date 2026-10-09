import Mettapedia.GraphTheory.FourColor.RotationPatchCommandComposition
import Lean.Util.CollectAxioms

/-! Audit of exact command normalization, with actual shared final fields.
This does not establish existence of a successful repair history. -/

open Lean Elab Command
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let roots : List (Name × List Name) := [
    (``RotationPatchCommandComposition.merge_admitted, []),
    (``RotationPatchCommandComposition.run_admitted,
      [``RotationPatchCommandComposition.merge_admitted]),
    (``RotationPatchCommandComposition.run_proper,
      [``RotationPatchCommandComposition.run_admitted,
       ``RotationPatchCommands.admitted_proper]),
    (``RotationPatchCommandComposition.run_physical,
      [``RotationPatchCommandComposition.run_admitted,
       ``StoppedRowCommandCheck.stage_physical,
       ``RotationPatchCommands.admitted_physical]),
    (``RotationPatchCommandComposition.normalize_run,
      [``RotationPatchCommandComposition.merge_admitted]),
    (``RotationPatchCommandComposition.normalize_alternating, []),
    (``RotationPatchCommandComposition.normalize_length, []),
    (``RotationPatchCommandComposition.normalized_repair,
      [``RotationPatchCommandComposition.normalize_run,
       ``RotationPatchCommandComposition.normalize_alternating,
       ``RotationPatchCommandComposition.normalize_length])]
  let forbidden : List Name := [
    `FourColor, `MettapediaFourColor, `Lean.ofReduceBool,
    `Mettapedia.GraphTheory.FourColor.StoppedRowCommandData,
    `Mettapedia.GraphTheory.FourColor.StoppedRowC32Classification,
    `Mettapedia.GraphTheory.FourColor.GoertzelV24FiveTubeExclusion,
    `Mettapedia.GraphTheory.FourColor.ZigzagRing.five_tube_normalize,
    `Mettapedia.GraphTheory.FourColor.ZigzagRing.tube_support_eq]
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
  logInfo m!"Exact command composition: {roots.length} roots; \
    {inspected.toList.length} declarations in the combined dependency closure; \
    complete Four Colour, stored repair data and finite tube stabilization absent."
