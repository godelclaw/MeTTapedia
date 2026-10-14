import Mettapedia.GraphTheory.FourColor.L0BoundarySectorSemantics
import Lean.Util.CollectAxioms

/-! Dependency audit of the exact L₀ face-sector interpretation.
The audit includes recovery of every proper path input and literal rim
colourings. It does not assume useful colouring selection or a two-ring
classification of the surrounding map. -/

open Lean Elab Command Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let roots : List (Name × List Name) := [
    (``L0BoundarySectorSemantics.path_interpretation,
      [``FullereneL0ColourContract.OldExtension]),
    (``L0BoundarySectorSemantics.path_word_recovered,
      [``FullereneL0ColourContract.OldExtension]),
    (``L0BoundarySectorSemantics.path_edges_recovered,
      [``FullereneL0ColourContract.OldExtension]),
    (``L0BoundarySectorSemantics.path_sectors,
      [``L0BoundarySectorSemantics.path_word_recovered,
       ``L0BoundarySectorSemantics.path_edges_recovered]),
    (``L0BoundarySectorSemantics.path_colour_multiplicity, []),
    (``L0BoundarySectorSemantics.path_no_three_equal_corners, []),
    (``L0BoundarySectorSemantics.rim_interpretation,
      [``FullereneL0ColourContract.NewExtension]),
    (``L0BoundarySectorSemantics.rim_exists_iff,
      [``FullereneL0ColourContract.extension_seed]),
    (``L0BoundarySectorSemantics.path_rim_iff, []),
    (``L0BoundarySectorSemantics.path_literal_rim_iff,
      [``FullereneL0ColourContract.extension_of_new_col,
       ``FullereneL0ColourContract.new_proper_iff,
       ``L0BoundarySectorSemantics.path_rim_iff])]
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
        throwError m!"Missing literal interpretation dependency in {root}: {name}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
  logInfo m!"L0 sectors: {roots.length} roots; {all.toList.length} declarations; \
    every proper path input, joint boundary multiplicities and exact literal rim extension. \
    No complete Four Colour theorem, catalogue certificate or successful-choice supply."
