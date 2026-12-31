import MettapediaFourColor.StraightIsolatedMachines
import MettapediaFourColor.StraightIsolatedForbid
import MettapediaFourColor.StraightPoleWheelTen

/-!
# Circular upper bound at degree 10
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

theorem done10 : survey (n := 5) (covered book10)
    (fun a => wide.closes (triple 10 a) 10) := by
  decide +kernel

end Transfer


end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
