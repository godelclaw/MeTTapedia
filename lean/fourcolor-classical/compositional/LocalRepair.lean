import MettapediaFourColor.LocalDiagramFootprint
import MettapediaFourColor.LocalDiagramBlocks
import MettapediaFourColor.LocalDiagramTerminal
import MettapediaFourColor.LocalDiagramPrice
import MettapediaFourColor.LocalLockedFinish
import MettapediaFourColor.LocalGreedyLoop
import MettapediaFourColor.LocalNetworkRank
import MettapediaFourColor.LocalDepartureCapacity
import MettapediaFourColor.LocalDepartureRank
import MettapediaFourColor.LocalSplitFinish
import MettapediaFourColor.LocalPairChoice
import MettapediaFourColor.LocalLadderBest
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

def checkRepairRoots (title : String) (roots : List Name)
    (exclude : List Name := []) : CommandElabM Unit := do
  let env ← getEnv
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
        let plane := [`FourColor.Augment.Local.no_minimal_one,
          `FourColor.Augment.Local.fourColor_of_onePair, `FourColor.Augment.Local.drawing_of_onePair,
          `FourColor.Augment.Local.fourColor_of_residual, `FourColor.Augment.Local.drawing_of_residual]
        if exclude.contains (privateToUserName n) ||
          (!plane.contains root && Name.isPrefixOf `FourColor.Hypermap.MinimalCounterExample n) ||
          [`FourColor.fourColorTheorem, `FourColor.BasicFourColor, `FourColor.CompositionalComplete,
             `FourColor.Bulk, `FourColor.Discharge,
            `FourColor.Present, `FourColor.Configurations, `FourColor.Reduce,
            `FourColor.ClassicalAssembly, `FourColor.TriangleChainComplete,
            `FourColor.theConfigs, `FourColor.theDrules, `FourColor.reducible_all,
            `FourColor.theRedpart, `FourColor.redpartSound_theRedpart].any (·.isPrefixOf n) then
          throwError m!"Unexpected dependency in {root}: {n}"
        if let some d := env.find? n then
          todo := d.getUsedConstantsAsSet.toList ++ todo
  logInfo m!"{title} audit passed for {roots.length} roots and {seen.toList.length} declarations."

run_cmd do
  let roots := [``unrestricted_iff, ``fits_actual_iff_route_step, ``actual_step_cost_iff,
    ``exists_minimum_change, ``joint_switch, ``switch_rank_iff, ``Switch.of_loss,
    ``Departure.Exact.arrival, ``Departure.Ready.realize, ``Departure.Joint.restrict,
    ``Departure.pairwise_iff, ``Departure.joint_iff, ``Departure.ranks, ``Departure.bounded_iff,
    ``Departure.Rail.omit_one, ``Departure.Rail.sharp,
    ``Departure.network_iff, ``Departure.Realizes.determined, ``Departure.Realizes.decompose,
    ``Departure.network_ranks, ``Departure.Realizes.offset, ``Departure.network_bounds_iff,
    ``Departure.tick_card, ``Departure.gate, ``Departure.greedy, ``Departure.stable,
    ``Departure.Schedule.compare, ``Departure.Schedule.fixed_start, ``Departure.Schedule.fixed_ends,
    ``Departure.closed_optimum, ``Departure.minimum_toll,
    ``Diagram.trim, ``Diagram.Small.disjoint, ``Diagram.combine, ``Diagram.price_eq,
    ``Diagram.attained, ``Diagram.overload,
    ``Diagram.allowed_iff, ``Diagram.eligible_iff, ``Diagram.visit_valid,
    ``Diagram.exact_changes, ``Diagram.unavoidable,
    ``Diagram.combine_for, ``Diagram.toll_trim, ``Diagram.combined_trim,
    ``Diagram.used_iff, ``Diagram.combined_eq, ``Diagram.blocks,
    ``Diagram.pin_run, ``Diagram.pin_side, ``Diagram.exact_quote, ``Diagram.priced, ``Diagram.budget_iff,
    ``Plan.feasible_iff, ``Plan.Clear.lift, ``Plan.Run.remainder, ``Plan.at_iff,
    ``Plan.rank_eq, ``Plan.limit_iff, ``Plan.regions_iff, ``Plan.finish_iff,
    ``Plan.finish_walk, ``Plan.colour,
    ``Exterior.paste, ``Exterior.profile_iff, ``Exterior.joint_iff,
    ``Exterior.reserve_dominates, ``Exterior.reserve_iff, ``regional_iff, ``regional_path, ``regional_finish,
    ``buffered_finish, ``one_pair_finish, ``six_connected,
    ``Peak.progress, ``opening_supply, ``Density.four_fifths, ``Escort.follow,
    ``buffered_sweep, ``exact_budget, ``Core.exact, ``Together.join, ``Least.block,
    ``Core.expose_with_complement, ``complementary_full, ``Route.pair_repair_iff, ``Route.terminal_of_pair,
    ``Route.release_iff, ``Route.finish_release, ``Route.bridge_iff,
    ``Route.Split.reconstruct, ``Route.split_iff, ``Route.terminal_iff_split, ``Route.strict_pair_iff,
    ``Route.release_path, ``Route.crosses_release, ``Route.release_lower,
    ``Ladder.repair, ``Ladder.start_not_peak, ``Ladder.Best.finish, ``Single.four, ``Boundary.next, ``Levels.seam]
  checkRepairRoots "Local repair" roots
