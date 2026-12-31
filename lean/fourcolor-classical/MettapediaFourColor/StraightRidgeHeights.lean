import MettapediaFourColor.StraightRidgeSites

/-!
# The middle three positions suffice for an eight-state account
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

abbrev Slot := Option View

def mode : Slot → ℕ
  | none => 0
  | some x =>
    match 100*x.r + 10*x.m + x.l with
    | 567 => 1
    | 557 | 565 | 566 | 576 => 2
    | 575 | 755 => 4
    | 646 => 5
    | 466 => 6
    | 467 => 7
    | _ => if x.r = 6 ∧ x.l ≠ 4 ∧ (x.m ≠ 5 ∨ x.l ≠ 5) then 0 else 3

def heights : List (ℤ × ℤ) := [(0,-6),(-4,-4),(-4,-6),(-6,-6),(-8,-6),(-12,-6),(-12,-12),(-14,-14)]

def peak (p : Bool) (i : ℕ) :=
  let ab := heights[i]?.getD (0,0)
  if p then ab.2 else ab.1

/-- An empty entry denotes an absent transition. -/
def matrix : List (List (Option ℤ)) := [
  [some 0,some 0,some 0,some 0,some 0,some 0,none,none],
  [some 2,none,none,some 2,some 0,none,none,none],
  [some 0,some 0,some 0,some 4,some 4,some 0,none,none],
  [some 6,some 8,some 6,some 6,some 4,some 0,some 0,some (-2)],
  [none,some 8,some 8,some 6,some 4,none,none,none],
  [some 12,none,none,some 6,none,none,none,none],
  [some 12,none,none,some 12,none,none,none,none],
  [some 14,none,none,some 14,some 12,none,none,none]]

def bound (i j : ℕ) := (matrix[i]?.getD [])[j]?.join

def slots : List Slot := none :: coldSites.map some

def legal : Slot → Slot → Bool
  | none, none => true
  | some x, none => x.a == 7
  | none, some y => y.c == 7
  | some x, some y => decide (SimpleStep x y)

def weight : Slot → Slot → ℤ
  | none, _ => 0
  | some x, y => rate x.plain + (match y with
      | none => 0
      | some v => fee x.plain v.plain) + if x.stop then 12 else 0

end Ridge

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
