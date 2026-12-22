import SphericalRepair
import MettapediaFourColor.LocalGeometric
import MettapediaFourColor.LocalEscortCore
import MettapediaFourColor.LocalSixEdits

/-! Conditional reduction of spherical selection to the remaining one-pair geometry. -/

open FourColor.Augment FourColor.Augment.Local

run_cmd do
  checkRepairRoots "Geometric repair"
    [``six_connected, ``six_iff, ``Escort.sparse, ``Escort.peak_iff,
     ``Core.exact_pair, ``Core.expose_with_complement, ``has_rim, ``one_pair,
     ``narrow_of_rim, ``FourColor.Augment.Local.residual, ``onePair_of_residual, ``spherical_of_onePair]
