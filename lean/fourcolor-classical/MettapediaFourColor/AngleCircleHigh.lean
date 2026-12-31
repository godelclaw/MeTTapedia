import MettapediaFourColor.AngleCircleJudge

/-!
# Checking rings of degrees nine and ten
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle.Circle
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open Port Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Station Ternary EvenWheelBoundaryReading
set_option backward.isDefEq.respectTransparency false

section
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000 in
-- All degree-nine roots, joins and shared marks.
theorem degreeNine : evaluate 4 (roots 4) := by decide +kernel

set_option maxHeartbeats 8000000 in
-- All degree-ten roots, joins and shared marks.
theorem degreeTen : evaluate 5 (roots 5) := by decide +kernel
end

end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Circle
