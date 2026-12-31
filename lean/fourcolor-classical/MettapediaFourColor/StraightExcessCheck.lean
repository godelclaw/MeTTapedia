import MettapediaFourColor.StraightExcessHeights

/-!
# The two bounds on one link of the rim
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction hiding none
open Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
open Port.Wheel Parallel Ternary

namespace Excess
open View

set_option maxRecDepth 32768
set_option Elab.async false

def audit := slots.all fun x => slots.all fun y =>
  !legal x y || decide (Fair x y)

set_option maxHeartbeats 1500000 in
-- Compare pairs of local readings including both possible marks and a gap.
private theorem links : audit := by decide +kernel

theorem step {x y : Slot} (hx : x ∈ slots) (hy : y ∈ slots)
    (ok : legal x y) : Fair x y := by
  have t := List.all_eq_true.mp (List.all_eq_true.mp links x hx) y hy
  simp only [ok,Bool.not_true,Bool.false_or] at t
  exact of_decide_eq_true t

end Excess

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
