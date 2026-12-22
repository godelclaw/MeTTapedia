import MinimalRepair
import MettapediaFourColor.AugmentAudit
import MettapediaFourColor.LocalAudit
import MettapediaFourColor.LocalNonagonChoice
import MettapediaFourColor.LocalContactSupply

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
