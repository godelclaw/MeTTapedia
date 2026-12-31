import MettapediaFourColor.StraightIsolatedMachines
import MettapediaFourColor.StraightIsolatedForbid
import MettapediaFourColor.StraightPoleWheelTwelve

/-!
# Circular upper bound at degree 12
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
open Port.Wheel Parallel Ternary


namespace Transfer
open Incidence

set_option maxRecDepth 32768
set_option Elab.async false

theorem done12 : survey (n := 7) (covered book12)
    (fun a => wide.closes (triple 12 a) 12) := by
  decide +kernel

end Transfer


end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
