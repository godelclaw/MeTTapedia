import Mettapedia.GraphTheory.FourColor.ClosedCycleKempeMemory
import Lean.Util.CollectAxioms

/-! Audit the literal cube, its closed component switch and the failure of a
joint rung word to determine a subsequent component query. Complete colouring
endpoints and source colouring certificates must be absent. -/

open Lean Elab Command
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let roots : List (Name × List Name) := [
    (``ClosedCycleKempeMemory.reading_bijective, []),
    (``ClosedCycleKempeMemory.reading_vertex, []),
    (``ClosedCycleKempeMemory.reading_alpha, []),
    (``ClosedCycleKempeMemory.before_proper, []),
    (``ClosedCycleKempeMemory.after_proper, []),
    (``ClosedCycleKempeMemory.top_component,
      [``ClosedCycleKempeMemory.top_steps]),
    (``ClosedCycleKempeMemory.physical_switch,
      [``ClosedCycleKempeMemory.selected_region]),
    (``ClosedCycleKempeMemory.rungs_not_selected, []),
    (``ClosedCycleKempeMemory.same_joint_word, []),
    (``ClosedCycleKempeMemory.before_disconnected,
      [``ClosedCycleKempeMemory.key_of_connected]),
    (``ClosedCycleKempeMemory.after_connected,
      [``ClosedCycleKempeMemory.new_steps]),
    (``ClosedCycleKempeMemory.no_joint_word_component_observer,
      [``ClosedCycleKempeMemory.before_proper, ``ClosedCycleKempeMemory.after_proper,
        ``ClosedCycleKempeMemory.same_joint_word, ``ClosedCycleKempeMemory.before_disconnected,
        ``ClosedCycleKempeMemory.after_connected])]
  let forbidden : List Name := [
    `FourColor, `MettapediaFourColor, `AutoBooks, `Lean.ofReduceBool, `sorryAx,
    `Mettapedia.GraphTheory.Basic,
    `Mettapedia.GraphTheory.FourColor.CubicRotationByteCertificate,
    `Mettapedia.GraphTheory.FourColor.StoppedResidualJointRepair,
    `Mettapedia.GraphTheory.FourColor.ResidualInteriorStopping,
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
  logInfo m!"Closed component memory: {roots.length} roots; \
    {inspected.toList.length} declarations in the combined dependency closure; \
    literal prism incidence, proper endpoints, one physical closed component \
    switch, unchanged joint rung word and changed later connectivity checked."
