import MettapediaFourColor.StraightIsolatedMachines
import MettapediaFourColor.StraightIsolatedForbid
import MettapediaFourColor.StraightPoleWheelEight

/-!
# Circular upper bound at degree 8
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

theorem done8 : survey (n := 3) (covered book8)
    (fun a => wide.closes (triple 8 a) 8) := by
  decide +kernel

end Transfer


end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
