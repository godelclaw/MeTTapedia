import MettapediaFourColor.FanHoleReconstruction
import MettapediaFourColor.FanHoleUnaffected
import MettapediaFourColor.FanHoleStencil
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.IndependentThreeColourExtension.reconstruct,
    ``FourColor.IndependentThreeColourExtension.whole_witness,
    ``FourColor.FanHoleStencil.degree_parity,
    ``FourColor.FanHoleStar.chart_injective,
    ``FourColor.FanHoleStar.rotation_firstReturn,
    ``FourColor.FanHoleStar.cyclic_filled,
    ``FourColor.FanHoleStar.sphere_filled,
    ``FourColor.FanHoleStar.filled_strict_darts,
    ``FourColor.FanHoleStar.edge_preserved_away,
    ``FourColor.FanHoleStar.degree_balance,
    ``FourColor.FanHoleStar.degree_parity,
    ``FourColor.FanHoleStar.reconstruct,
    ``FourColor.FanHoleStar.reconstruct_kept,
    ``FourColor.FanHoleStar.reconstruct_hub,
    ``FourColor.FanHoleStar.four_colourable_of_parity,
    ``FourColor.FanHoleStar.unaffected_degree,
    ``FourColor.FanHoleStar.unaffected_neighbour,
    ``FourColor.FanHoleStar.unaffected_boundary]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.Bulk, `FourColor.Present, `FourColor.Configurations,
    `FourColor.theConfig, `FourColor.theRedpart, `FourColor.Discharge,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.TriangleChainComplete,
    `FourColor.P2Replay62, `FourColor.WheelComplete,
    `FourColor.DiamondProfileData, `FourColor.WheelRepairData,
    `FourColor.ExceptionalRepairData, `FourColor.check_reducible_valid,
    `FourColor.check_reducible_valid_num, `FourColor.check_reducible_valid_at,
    `FourColor.Hypermap.MinimalCounterExample,
    `FourColor.MinimalExceptionalEmbedding]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut all : NameSet := {}
  for root in roots do
    let mut todo := [root]
    let mut seen : NameSet := {}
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
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Native fan filling and independent-star transport: {roots.length} roots; {all.toList.length} declarations."
