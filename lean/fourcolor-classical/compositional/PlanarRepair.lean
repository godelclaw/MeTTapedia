import MettapediaFourColor.LocalTwinTrace
import MettapediaFourColor.LocalPhaseSquareDecision
import MinimalRepair
import MettapediaFourColor.AugmentAudit
import MettapediaFourColor.LocalAudit
import MettapediaFourColor.LocalNonagonChoice
import MettapediaFourColor.LocalContactSupply
import MettapediaFourColor.LocalDualBypass
import MettapediaFourColor.LocalCapDisk
import MettapediaFourColor.LocalCapRemote
import MettapediaFourColor.LocalTwinReturn

/-! Conditional transfer to plane maps through the reference minimality argument. -/

open FourColor.Augment.Local

run_cmd do
  checkRepairRoots "Plane drawing repair"
    [``FourColor.Augment.tait_of_remaining, ``no_minimal_one, ``fourColor_of_onePair,
     ``drawing_of_onePair, ``fourColor_of_residual, ``drawing_of_residual]

run_cmd do
  checkRepairRoots "Face selection"
    [``Partner.force, ``Partner.connected_of_state, ``Slots.Chart.spherical,
     ``Nonagon.geometry, ``Nonagon.spherical, ``Nonagon.cycles, ``Nonagon.incident,
     ``Nonagon.distinct, ``Nonagon.exact_class, ``Nonagon.trapped, ``Nonagon.escape,
     ``ShortFaces.twelve, ``Contact.moves, ``Contact.four, ``Contact.supply, ``Contact.of_minimal]

run_cmd do
  checkRepairRoots "Matching cuts"
    [``FaceCut.cancel, ``FaceCut.separates, ``Belt.crossing, ``Belt.covered, ``Belt.bits,
     ``Belt.bypass, ``Belt.Success.colour, ``Belt.cut, ``Belt.restore, ``Belt.odd, ``Belt.five,
     ``Belt.count_marks, ``Belt.cycle, ``Belt.exact_cut, ``Belt.alternatives, ``Belt.shared,
     ``Belt.travel, ``Belt.test, ``Belt.paired, ``Belt.gain, ``Belt.of_minimal,
     ``FaceCut.jump, ``FaceCut.jump_field, ``FaceCut.cancelOn, ``FaceCut.disjoint, ``FaceCut.end_face,
     ``Belt.span, ``Belt.one_large, ``Belt.dichotomy, ``Belt.of_minimal_general]

run_cmd do
  checkRepairRoots "Cap and pentagon"
    [``Cap.Cell.phase, ``Cap.Strip.propagate, ``Cap.Strip.finish, ``Cap.retain,
     ``Cap.Ports.Matching.shortest, ``Cap.Rim.exchange, ``Cap.other_leaf, ``Cap.leaf_port,
     ``Cap.Ends.pair, ``Cap.circuit, ``Cap.Circuit.carry, ``Cap.Disk.noncrossing,
     ``Cap.Disk.pairing, ``Cap.supplied, ``Cap.one_side, ``Cap.detour, ``Cap.Bend.splice,
     ``Cap.Bend.return_path, ``Cap.Bend.finish, ``Cap.Bend.facial, ``Cap.corners,
     ``Cap.AllSpokes.avoid, ``Cap.AllSpokes.exchange, ``Cap.saturated, ``Cap.seven_or_finish,
     ``Cap.facial_five, ``Cap.choices, ``Cap.gain, ``Cap.of_minimal, ``Cap.twelve]

run_cmd do
  checkRepairRoots "Interaction of two cuts"
    [``Cap.Five.exchange_of_disjoint, ``Cap.Five.touch, ``Cap.lower_edge, ``Cap.separates_except, ``Cap.failed_bit,
     ``Cap.corner, ``Cap.other_bit, ``Cap.crossing_face, ``Cap.Crossing.sector,
     ``Cap.nonadjacent, ``Cap.middle, ``Cap.one_sector, ``Cap.return_of_failure,
     ``Cap.exchange_or_return, ``Cap.constrained_twelve, ``Cap.constant_other, ``Cap.Crossing.both,
     ``Cap.Return.remote, ``Cap.finish_or_remote, ``Cap.improve]

run_cmd do
  checkRepairRoots "Two changes of partner"
    [``TwoCycles.move, ``TwoCycles.rigid, ``TwoCycles.pinned, ``TwoCycles.classify, ``TwoCycles.two,
     ``TwinCut.geometry, ``TwinCut.spherical, ``TwinCut.incident, ``TwinCut.input,
     ``TwinCut.twoCycles, ``TwinCut.nine, ``TwinCut.exact_two, ``TwinCut.fixed,
     ``TwinCut.fixed_unfinished, ``TwinCut.finish_after_change, ``TwinCut.colourable,
     ``TwoCycles.separates, ``TwinCut.pentagon, ``TwinCut.opposite, ``TwinCut.remote]

run_cmd do
  checkRepairRoots "Cycle intersections"
    [``Cap.far_index, ``Cap.Side.cycle, ``Cap.Side.agree, ``Cap.first_entry, ``Cap.third,
     ``Cap.square_on, ``Cap.oriented, ``Cap.window, ``Cap.reverse_window,
     ``Cap.cycles, ``Cap.improve_of_no_window,
     ``Cap.windowed_twelve, ``TwinCut.actual_window]

run_cmd do
  checkRepairRoots "Intersections and circuit selection"
    [``Cap.first_entry_of_touch, ``Cap.oriented_of_touch,
     ``Cap.Side.closed, ``Cap.Side.sub_largest, ``Cap.Side.largest, ``Cap.nested_of_miss,
     ``Cap.touch_iff_no_nesting, ``Cap.SquareOn.not_nested,
     ``Cap.AllWindows.crossed, ``Cap.allWindows_iff, ``Cap.Five.crossed_of_failure,
     ``Cap.Five.both_finish, ``Cap.finish_of_missing_window,
     ``Cap.Encloses.traps, ``Cap.isolate_iff, ``Cap.Five.circuit_finish,
     ``Cap.Five.free_pentagon, ``Cap.Opening.finish, ``Cap.corner_forced, ``Cap.Opening.gain,
     ``Partner.joint_iff, ``Partner.family_iff, ``Partner.clash_at, ``Partner.no_clash_iff,
     ``Cap.Opening.clash, ``Cap.isolate_pairs_iff, ``Cap.Five.gain_of_pairs,
     ``TwinCut.separate_choices_fail, ``TwinCut.left_open, ``TwinCut.right_open, ``TwinCut.openings,
     ``TwinCut.finish_by_corner, ``TwinCut.colour_by_corner]
    [`FourColor.Augment.Local.TwinCut.finishCode, `FourColor.Augment.Local.TwinCut.walkCode,
     ``TwinCut.finish_after_change, ``TwinCut.colourable, ``TwinCut.exact_two]

run_cmd do
  checkRepairRoots "Conflict and return"
    [``Partner.equal_of_seeds, ``Partner.one_spare, ``Cap.touch_iff_return,
     ``ReturnSite.transfer, ``Confined.fixed, ``Cap.Trace.spread, ``Cap.Trace.read,
     ``Cap.safe_iff, ``Cap.safe_eq, ``Cap.return_decision, ``Slots.testBitAt_sound,
     ``Cap.same_region, ``Cap.pullback, ``Cap.recut_eq, ``Cap.retarget, ``Cap.retarget_iff,
     ``Cap.changed_site, ``Partner.square_iff, ``Partner.square_finish,
     ``TwinCut.Switch.facial, ``TwinCut.Switch.only, ``TwinCut.Switch.circuits,
     ``TwinCut.Switch.individual, ``TwinCut.Switch.clash, ``TwinCut.Switch.other_mark,
     ``TwinCut.Switch.closure, ``TwinCut.Switch.stuck, ``TwinCut.Switch.no_descent,
     ``TwinCut.Switch.identical, ``TwinCut.Switch.returns, ``TwinCut.Switch.table,
     ``TwinCut.Switch.one_beyond, ``TwinCut.Switch.colour,
     ``PhaseSquare.geometry, ``PhaseSquare.spherical, ``PhaseSquare.facial,
     ``PhaseSquare.spare_cycles, ``PhaseSquare.requests, ``PhaseSquare.no_pinned_finish,
     ``PhaseSquare.marks_iff, ``PhaseSquare.no_direct, ``PhaseSquare.detour,
     ``PhaseSquare.finish, ``PhaseSquare.square, ``PhaseSquare.invisible,
     ``PhaseSquare.three, ``PhaseSquare.same_view, ``PhaseSquare.no_view_descent, ``PhaseSquare.gain]
    [``TwinCut.finish_after_change, ``TwinCut.colourable, ``TwinCut.exact_two,
     ``TwinCut.finish_by_corner, ``TwinCut.colour_by_corner]
