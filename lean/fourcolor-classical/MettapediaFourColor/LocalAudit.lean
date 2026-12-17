import MettapediaFourColor.LocalHelixPins
import MettapediaFourColor.LocalHelixSupply
import MettapediaFourColor.LocalHelixWidth
import MettapediaFourColor.LocalPolarEndpoint
import MettapediaFourColor.LocalPaletteExit
import MettapediaFourColor.LocalEscort
import MettapediaFourColor.LocalMirrorRead
import MettapediaFourColor.LocalSixSharp
import MettapediaFourColor.LocalCrownLaw
import MettapediaFourColor.LocalShadowMove
import MettapediaFourColor.LocalResidual
import MettapediaFourColor.LocalCollar
import MettapediaFourColor.LocalShuttle
import MettapediaFourColor.LocalSeparation
import MettapediaFourColor.LocalRings
import MettapediaFourColor.LocalSides
import MettapediaFourColor.LocalReference
import MettapediaFourColor.LocalConnectivity
import MettapediaFourColor.LocalSupply
import MettapediaFourColor.LocalReserve
import MettapediaFourColor.LocalSweep
import Lean.Util.CollectAxioms

/-! Audit the locality laws and the conditional endpoint independently of the catalogue. -/

open Lean Elab Command
open FourColor Augment.Local

private def originalCertificate : Name → Bool
  | .str stem "reducible" =>
    stem.toString.startsWith "FourColor.Bulk.Cfg" || stem.toString.startsWith "FourColor.Bulk.Hyb"
  | _ => false

run_cmd do
  let env ← getEnv
  let forbidden := [`sorryAx, `Lean.ofReduceBool,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.TriangleChainComplete,
    `FourColor.Present, `FourColor.Reduce, `FourColor.Configurations,
    `FourColor.theConfigs, `FourColor.theRedpart, `FourColor.Discharge,
    `FourColor.theDrules, `FourColor.baseDrules, `FourColor.redpartSound_theRedpart,
    `FourColor.P2Replay62, `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `FourColor.checkCert_sound, `FourColor.check_reducible_valid,
    `FourColor.reducibility, `FourColor.reducible_all]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mustUse : List (Name × List Name) := [
    (``Helix.Unequal.supply, [``Helix.Unequal.Tape.across, ``Helix.Chart.colour]),
    (``Helix.wide, [``Helix.mesh, ``Helix.Bags.width, ``Helix.coloured]),
    (``Helix.Bags.width, [``Helix.Mesh.solid, ``Helix.Mesh.hits]),
    (``Helix.coloured, [``Helix.Stair.determined, ``Helix.Tape.fold, ``Helix.nine]),
    (``Helix.nine, [``Helix.Can.repeat_four, ``Helix.Can.word]),
    (``Helix.gain, [``Helix.coloured, ``Helix.Chart.colour, ``Helix.cut_conserved,
      ``Augment.Local.gain_of_tait]),
    (``Polar.spherical, [``Polar.two_sided, ``Polar.face_bound]),
    (``Polar.six, [``Polar.Bound.step, ``Polar.Border.blank]),
    (``Polar.impossible, [``Polar.north, ``Polar.south, ``NeutralPath.fixed]),
    (``Polar.immobile, [``Polar.must_release, ``edit_count]),
    (``Polar.traverse, [``Polar.handoff, ``Polar.patch_ball, ``Polar.vacancies]),
    (``Polar.local_launch, [``Polar.bridge_rank, ``Polar.north_only, ``Polar.south_only]),
    (``Polar.separation, [``Polar.spherical, ``Polar.six, ``Polar.impossible, ``Polar.immobile,
      ``Polar.four, ``Polar.traverse, ``Polar.local_launch, ``FourColor.Augment.terminal]),
    (``Palette.Disk.single, []),
    (``Palette.Disk.every_shift, [``Palette.Disk.meets, ``Palette.exclude]),
    (``Palette.Disk.story, [``Palette.Disk.legal, ``Palette.Disk.meets, ``Palette.Spans.step]),
    (``Route.iff_even, [``Route.fill, ``Route.path, ``Route.Runs.even]),
    (``Route.joint_iff, [``Route.fill, ``Route.graph_of_odd, ``Route.difference]),
    (``Route.chords.colour, [``Route.joint_of_pairs, ``Route.joint_iff, ``duet_finish]),
    (``Mirror.Cap.reflects, [``Mirror.corner]),
    (``Mirror.solution, [``Mirror.touches, ``Mirror.stripe_ok, ``Mirror.both_angles]),
    (``Mirror.unavoidable, [``Mirror.read, ``Mirror.Cap.reflects, ``Mirror.stride]),
    (``Mirror.separation, [``Mirror.solution, ``Mirror.read, ``Mirror.many]),
    (``Density.Fork.peak, [``initial_cost, ``drop]),
    (``Density.four_fifths, [``Density.Fork.peak, ``Density.bad.unique, ``Density.bad.room,
      ``Density.relay, ``Density.export_two]),
    (``Escort.cheap, [``Escort.path_ends, ``Escort.all_ends]),
    (``Escort.turn_offer, [``Escort.cheap, ``Escort.phase, ``Escort.reverse_wrong,
      ``Escort.reverse_old, ``cool_hold]),
    (``Escort.improve, [``Escort.turn_offer, ``Escort.trim, ``Escort.fill, ``Escort.leg]),
    (``Escort.follow, [``Escort.improve]),
    (``Escort.target, [``state_of_disjoint, ``Escort.coverage, ``Escort.third]),
    (``Escort.sparse, [``Escort.follow, ``Escort.target, ``FourColor.Augment.terminal]),
    (``Escort.peak_iff, [``Escort.sparse, ``Density.four_fifths]),
    (``Escort.strict_spherical, [``Escort.sparse, ``Density.four_fifths, ``NeutralPath.paid]),
    (``Pass.resolved, [``Pass.same_hub, ``Pass.shift, ``Pass.only]),
    (``Pass.join, [``Pass.resolved, ``Pass.star]),
    (``Tests.invariant, [``Pass.join]),
    (``twin_connected, [``Tests.invariant, ``twin_release, ``twin_conflict,
      ``close_fields, ``cool_hold]),
    (``six_connected, [``twin_connected]),
    (``six_iff, [``six_connected, ``state_of_tait, ``FourColor.Augment.terminal]),
    (``Dod.embedded, [``Dod.both, ``Dod.inj]),
    (``Dod.six, [``Dod.shore, ``Dod.classify, ``Dod.vertex_count]),
    (``Dod.fixed, [``Dod.fixed_tile, ``Dod.classify, ``Dod.losses, ``Dod.arm]),
    (``Dod.contrast, [``Dod.embedded, ``Dod.six, ``Dod.colour, ``Dod.cheap, ``grow,
      ``Dod.isolated, ``Dod.fixed, ``twin_connected, ``Dod.min_edges]),
    (``threshold, [``Dod.embedded, ``Dod.six, ``Dod.colour, ``Dod.missed, ``six_iff]),
    (``OneSide.turnover, [``OneSide.out]),
    (``OneSide.residual, [``OneSide.out]),
    (``Cover.descend, [``Cover.coarea]),
    (``Crown.base_sharp, [``Crown.three_cost, ``Crown.interval, ``Crown.windows]),
    (``Crown.six, [``Crown.shore, ``Cover.descend, ``Crown.base_sharp]),
    (``Crown.spherical, [``Crown.face_bound, ``Crown.two_sided, ``Crown.connected]),
    (``Crown.unique, [``Crown.price]),
    (``Crown.total, [``OneSide.turnover, ``Crown.unique]),
    (``Crown.sharp, [``OneSide.residual, ``StrictPath.keep, ``StrictPath.star, ``NeutralPath.keep]),
    (``Crown.spread, [``Crown.touches, ``Crown.travel]),
    (``Crown.schedules, [``Crown.around, ``Crown.strictTour, ``Crown.neutralTour,
      ``Crown.singleTour]),
    (``Crown.exact_steps, [``Crown.spherical, ``Crown.six, ``Crown.colour, ``Crown.schedules,
      ``Crown.total, ``Crown.spread, ``Crown.sharp, ``FourColor.Augment.terminal]),
    (``Rails.Trace.gone, []),
    (``Rails.Weave.echo, []),
    (``Rails.virtual, [``Rails.Weave.echo, ``Rails.Trace.gone]),
    (``Rails.Crosses.clear_one, [``Rails.virtual]),
    (``Rails.Crosses.mix, [``Rails.Crosses.clear_one]),
    (``Rails.Circuit.crosses, []),
    (``Rails.Circuit.mix, [``Rails.Circuit.crosses, ``Rails.Crosses.mix]),
    (``Rails.Sheet.advance, [``Rails.Sheet.extend]),
    (``Rails.Band.supply, [``Rails.Circuit.mix, ``Rails.Sheet.advance, ``Rails.normalize]),
    (``Rails.Band.colour, [``Rails.Band.supply, ``Rails.seam]),
    (``Rails.Band.exclusion, [``Rails.Band.colour, ``Rails.Band.shore]),
    (``duet_finish, []),
    (``Partner.flow, []),
    (``EqualArms.partners, []),
    (``Partner.link, [``Partner.weight_iff]),
    (``Partner.move, [``Single.move]),
    (``Partner.sites, [``Partner.link, ``Partner.move]),
    (``Clock.start, [``sides_of_single, ``Single.equalize]),
    (``Shadow.initial, []),
    (``Shadow.split_class, [``Shadow.conflict, ``Shadow.scripts]),
    (``Shadow.no_bit, [``Shadow.split_class, ``Shadow.covered]),
    (``Shadow.no_observation, [``Shadow.no_bit]),
    (``Shadow.two_impossible, [``Shadow.no_bit]),
    (``Shadow.three_suffice, []),
    (``Clock.separate, [``Single.recolour, ``Single.apart]),
    (``Clock.turn, [``Clock.separate]),
    (``Clock.ten, []),
    (``Clock.triangle, [``Clock.ten]),
    (``Clock.tape, [``Clock.turn]),
    (``Clock.exterior_even, [``Clock.tape, ``Clock.triangle]),
    (``Clock.no_ten, [``Clock.exterior_even, ``Clock.even_total]),
    (``Clock.alternate, [``Clock.tape, ``Clock.finite_five]),
    (``Clock.orbit, [``Clock.alternate, ``Clock.no_ten, ``Clock.tick_injective]),
    (``Clock.supply, [``Clock.start, ``Clock.orbit]),
    (``state_of_tait, [``signs_of_edges]),
    (``twelve_iff, [``state_of_tait, ``connected, ``FourColor.Augment.terminal]),
    (``selection_iff, [``state_of_tait, ``FourColor.Augment.from_cut]),
    (``FourColor.Augment.Local.residual, [``Clock.supply, ``Partner.sites, ``Rails.Band.exclusion,
      ``Rails.exclusion, ``Rings.colour, ``Least.pair, ``zero_of_tait]),
    (``onePair_of_residual, [``FourColor.Augment.Local.residual]),
    (``fourColor_of_residual, [``onePair_of_residual, ``fourColor_of_onePair]),
    (``drawing_of_residual, [``fourColor_of_residual]),
    (``NeutralPath.fixed, []),
    (``reimburse, []),
    (``Supported.exchange, [``reimburse]),
    (``Supported.fork, [``price_cut]),
    (``Ribbon.progress, [``Supported.fork]),
    (``Least.alternating, [``puncture]),
    (``Least.pair, [``puncture]),
    (``exchange_iff, []),
    (``Anchored.step, [``exchange_iff]),
    (``Least.crossing, [``Anchored.step]),
    (``Rails.junction, []),
    (``Rails.mixing, [``Rails.stagnant, ``Rails.Shut.constant]),
    (``Rails.passes, [``Rails.mixing]),
    (``Rails.parity, []),
    (``Rails.excess_even, [``Rails.parity]),
    (``Rails.paired, [``Rails.parity]),
    (``Rails.switch, []),
    (``Rails.normalize, [``Rails.paired, ``Rails.switch, ``Rails.excess_even]),
    (``Rails.Rung.advance, [``Rails.junction]),
    (``Rails.seam, []),
    (``Rails.Collar.colour, [``Rails.normalize, ``Rails.Rung.advance, ``Rails.seam]),
    (``Rails.exclusion, [``Rails.Collar.colour, ``Rails.mixing]),
    (``least_change, []),
    (``unrestricted_iff, [``necessary, ``padded_diff]),
    (``cool_hold, []),
    (``bridge, []),
    (``saddle, []),
    (``invariant, []),
    (``connected, [``invariant]),
    (``reaches_terminal, [``connected]),
    (``formula, []),
    (``retained, []),
    (``accounting, []),
    (``apply_gain, []),
    (``core_exists, []),
    (``Core.exact, []),
    (``Core.single, []),
    (``Peak.no_three, []),
    (``Peak.progress, []),
    (``pack, []),
    (``opening_supply, [``pack]),
    (``orient, []),
    (``signs_of_edges, []),
    (``near_perfect, []),
    (``single_of_minimal, []),
    (``Single.four, [``signs_of_edges, ``near_perfect]),
    (``Least.block, [``accounting]),
    (``narrow, [``core_exists]),
    (``Single.move, []),
    (``Single.equalize, []),
    (``EqualArms.spare, []),
    (``EqualArms.align, [``EqualArms.spare]),
    (``Reading.protected, []),
    (``Reading.advance, [``Reading.protected]),
    (``Rim.unlock, [``Reading.advance]),
    (``has_rim, [``short_orbit]),
    (``one_pair, [``Rim.unlock, ``EqualArms.align, ``Single.equalize]),
    (``no_minimal_one, [``has_rim, ``one_pair, ``narrow, ``single_of_minimal, ``Least.block]),
    (``fourColor_of_onePair, [``no_minimal_one, ``FourColor.fourColorTheorem_of_unavoidability]),
    (``drawing_of_onePair, [``fourColor_of_onePair]),
    (``neutral_iff, []),
    (``optimize, []),
    (``reach_optimum, []),
    (``finish_fixed, []),
    (``stabilize, []),
    (``Seam.rank_bounds, []),
    (``buffered_sweep, [``stabilize]),
    (``Together.join, [``Core.must]),
    (``Core.exact_pair, [``Together.join, ``two_sides]),
    (``Peak.block, [``Peak.exit]),
    (``Peak.short_jump, [``Peak.block]),
    (``strict_sweep, [``stage, ``Peak.short_jump, ``sample]),
    (``Sealed.localized, [``Peak.seam_energy, ``Sealed.propagation]),
    (``Sealed.stage, [``Sealed.localized]),
    (``spatial_strict, [``Sealed.stage, ``sample]),
    (``Levels.sweep, [``Levels.distance]),
    (``Rings.strict, [``spatial_strict, ``Levels.sweep]),
    (``Rings.colour, [``Rings.state, ``FourColor.Augment.terminal]),
    (``Gap.cross, [``count]),
    (``Gap.width, [``Gap.cross]),
    (``Gap.radius, [``Gap.cross]),
    (``Barrel.six, [``Barrel.clear, ``Barrel.alternating]),
    (``Barrel.sphere, [``Barrel.count_faces, ``Barrel.two_sided, ``Barrel.directed_inj]),
    (``Barrel.separation, [``Barrel.sphere, ``Barrel.six, ``Barrel.strict_lower,
      ``Gap.width, ``Gap.radius, ``Rings.colour, ``Rings.strict, ``optimize])]
  let roots := mustUse.map Prod.fst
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
        unless [``single_of_minimal, ``no_minimal_one, ``fourColor_of_onePair,
            ``drawing_of_onePair, ``fourColor_of_residual, ``drawing_of_residual].contains root do
          if [`FourColor.Hypermap.MinimalCounterExample,
              `Mettapedia.GraphTheory.FourColor.GoertzelV24TwoEdgeCutMinimality ++
                `GraphBackedVertexMinimalTaitCounterexample
              ].any (·.isPrefixOf name) then
            throwError m!"Minimality used in {root}: {name}"
        if originalCertificate name || forbidden.any (·.isPrefixOf name) then
          throwError m!"Forbidden dependency in {root}: {name}"
        if let some declaration := env.find? name then
          todo := declaration.getUsedConstantsAsSet.toList ++ todo
    for (consumer,dependencies) in mustUse do
      if consumer == root then
        for dependency in dependencies do
          unless seen.contains dependency do
            throwError m!"Missing required dependency in {root}: {dependency}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
  logInfo m!"Locality and deficiency: {roots.length} roots, \
    {all.toList.length} declarations, standard axioms only."
