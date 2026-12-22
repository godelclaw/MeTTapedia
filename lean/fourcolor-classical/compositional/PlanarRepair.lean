import MinimalRepair
import MettapediaFourColor.AugmentAudit
import MettapediaFourColor.LocalAudit
import MettapediaFourColor.LocalNonagonChoice
import MettapediaFourColor.LocalContactSupply
import MettapediaFourColor.LocalDualBypass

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
