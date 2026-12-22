import SphericalRepair
import MettapediaFourColor.LocalGeometric
import MettapediaFourColor.LocalEscortCore
import MettapediaFourColor.LocalSixEdits
import MettapediaFourColor.IntrinsicReductionAudit
import MettapediaFourColor.MinimumFiveFanAudit
import MettapediaFourColor.FiveCylinderLocality
import MettapediaFourColor.CylinderCut

/-! Conditional reduction of spherical selection to the remaining one-pair geometry. -/

open FourColor.Augment FourColor.Augment.Local

run_cmd do
  checkRepairRoots "Geometric repair"
    [``six_connected, ``six_iff, ``Escort.sparse, ``Escort.peak_iff,
     ``Core.exact_pair, ``Core.expose_with_complement, ``has_rim, ``one_pair,
     ``narrow_of_rim, ``FourColor.Augment.Local.residual, ``onePair_of_residual, ``spherical_of_onePair]

run_cmd do
  checkRepairRoots "Cylinder constructions and limits"
    [``FourColor.FiveCylinder.all_rows_colourable, ``FourColor.FiveCylinder.all_rows_polygon_reduction,
     ``FourColor.FiveCylinderPalette.necessary, ``FourColor.FiveCylinderPalette.sharp,
     ``FourColor.FiveCylinderPalette.stars, ``FourColor.FiveCylinderPalette.hubs_spread,
     ``FourColor.FiniteCylinder.Cut.exact_cut, ``FourColor.FiniteCylinder.Cut.states,
     ``FourColor.FiniteCylinder.Cut.short]
