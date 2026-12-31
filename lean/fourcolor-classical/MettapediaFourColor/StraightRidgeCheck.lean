import MettapediaFourColor.StraightRidgeHeights

/-!
# Every permitted transfer respects the two alternating heights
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

namespace Ridge
open View

def within (i j : ℕ) (w : ℤ) := (bound i j).any fun t => decide (w ≤ t)

def tableOK (i j : ℕ) := (bound i j).all fun t =>
  decide (∀ p : Bool, t - (peak (!p) j - peak p i) ≤ 6)

set_option maxRecDepth 32768
set_option Elab.async false

private theorem table : ∀ i j : Fin 8, tableOK i j := by decide +kernel

set_option maxHeartbeats 1000000 in
-- Account for the finite check on the permitted successive readings.
private theorem compare : slots.all fun x => slots.all fun y =>
    !legal x y || within (mode x) (mode y) (weight x y) := by
  decide +kernel

private theorem small : slots.all fun x => decide (mode x < 8) := by decide +kernel

theorem step {x y : Slot} (hx : x ∈ slots) (hy : y ∈ slots)
    (ok : legal x y) (p : Bool) :
    weight x y - (peak (!p) (mode y) - peak p (mode x)) ≤ 6 := by
  have sm (v : Slot) (h : v ∈ slots) : mode v < 8 :=
    of_decide_eq_true (List.all_eq_true.mp small v h)
  have lim : tableOK (mode x) (mode y) := table ⟨_,sm x hx⟩ ⟨_,sm y hy⟩
  have t := List.all_eq_true.mp (List.all_eq_true.mp compare x hx) y hy
  unfold tableOK at lim
  simp only [ok,Bool.not_true,Bool.false_or,within] at t
  cases h : bound (mode x) (mode y) with
  | none => simp [h] at t
  | some a =>
    simp [h] at t lim
    cases p <;> simp only [Bool.not_false,Bool.not_true] <;> omega

end Ridge

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
