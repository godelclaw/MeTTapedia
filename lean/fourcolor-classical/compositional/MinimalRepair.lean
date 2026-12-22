import GeometricRepair
import MettapediaFourColor.LocalMarkTravel
import MettapediaFourColor.LocalSphericalSelection

/-! From one exchange hypothesis to componentwise spherical four-colourability. -/

open FourColor.Augment.Local
open Mettapedia.GraphTheory.FourColor.Compositional

run_cmd do
  checkRepairRoots "Minimal graph repair"
    [``CyclicMatchingRotation.rotation_of_successor, ``CyclicMatchingRotation.noncrossing_rotate,
     ``FiveCutWordTransfers.noncrossing_reflect, ``FourColor.MinimalSingletonContract.one_zero,
     ``single_of_minimal, ``Partner.avoid_iff, ``Partner.finish, ``Partner.Escape.colour,
     ``Partner.six_escape, ``Partner.six_pivots, ``Partner.seven_pivot, ``Partner.eight_pivot,
     ``Residual.no_escape, ``Visits.five, ``Visits.six, ``Visits.seven, ``Visits.eight,
     ``twenty_of_minimal, ``geometry_of_minimal, ``minimal_excluded_of_pair,
     ``minimal_excluded_of_residual, ``tait_of_onePair, ``onePair_iff_spherical_tait,
     ``residualGain_iff_spherical_tait, ``spherical_four_of_residual]
