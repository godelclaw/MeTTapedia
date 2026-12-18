import MettapediaFourColor.LocalBoundaryProfile
import MettapediaFourColor.LocalBufferedSwitch
import MettapediaFourColor.LocalConnectivity
import MettapediaFourColor.LocalSixConnectivity
import MettapediaFourColor.LocalOrient
import MettapediaFourColor.LocalBlocks
import MettapediaFourColor.LocalEscortWalk
import MettapediaFourColor.AugmentDensity
import MettapediaFourColor.LocalSupply
import MettapediaFourColor.LocalLevels
import MettapediaFourColor.LocalLeast
import MettapediaFourColor.LocalJoin
import MettapediaFourColor.LocalThread
import Lean.Util.CollectAxioms

/-! # Constructive repair laws and their dependency audit -/

open Lean Elab Command
open FourColor.Augment FourColor.Augment.Local

run_cmd do
  let env ← getEnv
  let roots := [``unrestricted_iff, ``fits_actual_iff_route_step, ``actual_step_cost_iff,
    ``exists_minimum_change, ``joint_switch, ``switch_rank_iff, ``Switch.of_loss,
    ``Exterior.paste, ``Exterior.profile_iff, ``Exterior.joint_iff, ``regional_iff, ``regional_path, ``regional_finish,
    ``buffered_finish, ``one_pair_finish, ``six_connected,
    ``Peak.progress, ``opening_supply, ``Density.four_fifths, ``Escort.follow,
    ``buffered_sweep, ``exact_budget, ``Core.exact, ``Together.join, ``Least.block,
    ``Single.four, ``Boundary.next, ``Levels.seam]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : NameSet := {}
  for root in roots do
    for ax in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains ax do
        throwError m!"Unexpected axiom in {root}: {ax}"
    let mut todo := [root]
    while !todo.isEmpty do
      let n := todo.head!
      todo := todo.tail!
      unless seen.contains n do
        seen := seen.insert n
        if [`FourColor.fourColorTheorem, `FourColor.Bulk, `FourColor.Discharge,
            `FourColor.Present, `FourColor.Configurations, `FourColor.Reduce,
            `FourColor.ClassicalAssembly, `FourColor.TriangleChainComplete,
            `FourColor.theConfigs, `FourColor.theDrules, `FourColor.reducible_all,
            `FourColor.Hypermap.MinimalCounterExample].any (·.isPrefixOf n) then
          throwError m!"Unexpected dependency in {root}: {n}"
        if let some d := env.find? n then
          todo := d.getUsedConstantsAsSet.toList ++ todo
  logInfo m!"Local repair audit passed for {roots.length} roots and {seen.toList.length} declarations."
