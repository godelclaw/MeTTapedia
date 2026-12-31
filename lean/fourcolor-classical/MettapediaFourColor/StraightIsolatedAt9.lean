import MettapediaFourColor.StraightIsolatedMachines
import MettapediaFourColor.StraightIsolatedForbid

/-!
# Circular upper bound at degree 9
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

theorem done9 : survey (n := 4) crowded
    (fun a => wide.closes (triple 9 a) 9) := by
  decide +kernel

end Transfer


end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
