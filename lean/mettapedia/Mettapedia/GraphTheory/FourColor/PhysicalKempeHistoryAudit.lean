import Mettapedia.GraphTheory.FourColor.PortTangleKempeHistory
import Mettapedia.GraphTheory.FourColor.PhysicalKempeBoundaryGeometry
import Mettapedia.GraphTheory.FourColor.BranchedCornerOpen
import Lean.Util.CollectAxioms

/-! Audit finite physical histories, arbitrary-width noncrossing and literal
cyclic patch sewing. No geometric occurrence supply is asserted. -/

open Lean Elab Command Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let roots : List Name := [
    ``PortTangleKempeHistory.History.trans,
    ``PortTangleKempeHistory.History.isProper,
    ``PortTangleKempeHistory.globalSwitch_history,
    ``PortTangleKempeHistory.boundarySwitch_history,
    ``PortTangleKempeHistory.boundarySwitch_word,
    ``PhysicalKempeBoundaryGeometry.arcWitness_of_lt,
    ``PhysicalKempeBoundaryGeometry.orderedMate_noncrossing,
    ``BranchedCornerOpen.rho_at_star, ``BranchedCornerOpen.color]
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
  logInfo m!"Physical histories and geometry: {roots.length} roots; \
    {inspected.toList.length} declarations; finite switches, uniform cyclic arcs \
    and literal patch sewing."
