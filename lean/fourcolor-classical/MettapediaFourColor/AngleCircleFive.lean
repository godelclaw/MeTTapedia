import MettapediaFourColor.AngleCircleJudge

/-!
# Checking rings of degree 5
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle.Circle
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open Port Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Station Ternary EvenWheelBoundaryReading
set_option backward.isDefEq.respectTransparency false

section
set_option maxRecDepth 8192
set_option maxHeartbeats 15000000 in
-- Check all compatible joins and marks in this group of rotations.
private theorem block00 : Confirmed 0 ((roots 0).take 7) := ⟨by decide +kernel⟩

set_option maxHeartbeats 15000000 in
-- Check all compatible joins and marks in this group of rotations.
private theorem block01 : Confirmed 0 (((roots 0).take 8).drop 7) := ⟨by decide +kernel⟩

set_option maxHeartbeats 15000000 in
-- Check all compatible joins and marks in this group of rotations.
private theorem block02 : Confirmed 0 ((roots 0).drop 8) := ⟨by decide +kernel⟩

theorem degreeFive : Confirmed 0 (roots 0) :=
  merge_tests block00 (
    merge_tests block01 block02)

end

end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Circle
