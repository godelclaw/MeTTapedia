import MettapediaFourColor.AngleCircleJudge

/-!
# Checking rings of degrees 7 and 8
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle.Circle
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open Port Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Station Ternary EvenWheelBoundaryReading
set_option backward.isDefEq.respectTransparency false

section
set_option maxRecDepth 8192
set_option maxHeartbeats 15000000 in
-- Check all compatible joins and marks.
theorem degreeSeven : evaluate 2 (roots 2) := by decide +kernel

set_option maxHeartbeats 15000000 in
-- Check all compatible joins and marks.
theorem degreeEight : evaluate 3 (roots 3) := by decide +kernel

end

end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Circle
