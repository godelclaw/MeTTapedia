import MettapediaFourColor.AngleCircleJudge

/-!
# Checking rings of degree 6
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
private theorem block10 : Confirmed 1 ((roots 1).take 2) := ⟨by decide +kernel⟩

set_option maxHeartbeats 15000000 in
-- Check all compatible joins and marks in this group of rotations.
private theorem block11 : Confirmed 1 (((roots 1).take 13).drop 2) := ⟨by decide +kernel⟩

set_option maxHeartbeats 15000000 in
-- Check all compatible joins and marks in this group of rotations.
private theorem block12 : Confirmed 1 (((roots 1).take 14).drop 13) := ⟨by decide +kernel⟩

set_option maxHeartbeats 15000000 in
-- Check all compatible joins and marks in this group of rotations.
private theorem block13 : Confirmed 1 (((roots 1).take 21).drop 14) := ⟨by decide +kernel⟩

set_option maxHeartbeats 15000000 in
-- Check all compatible joins and marks in this group of rotations.
private theorem block14 : Confirmed 1 (((roots 1).take 24).drop 21) := ⟨by decide +kernel⟩

set_option maxHeartbeats 15000000 in
-- Check all compatible joins and marks in this group of rotations.
private theorem block15 : Confirmed 1 ((roots 1).drop 24) := ⟨by decide +kernel⟩

theorem degreeSix : Confirmed 1 (roots 1) :=
  merge_tests block10 (
    merge_tests block11 (
    merge_tests block12 (
    merge_tests block13 (
    merge_tests block14 block15))))

end

end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Circle
