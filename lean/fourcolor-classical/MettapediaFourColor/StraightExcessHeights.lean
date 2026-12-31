import MettapediaFourColor.StraightExcessSites

/-!
# Two parity heights and one unphased height per local reading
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

/-- The order is even, odd and unphased. The phase changes exactly
when the current vertex is not a pentagon. -/
def heights : Slot → ℤ × ℤ × ℤ
  | none => (0, -6, 0)
  | some x =>
    if x.c = 6 then
      if x.r = 6 then
        if x.m = 6 then
          if x.l = 4 then (-6, -6, -2)
          else (0, -6, -2)
        else if x.m = 0 then
          if x.l = 7 then (-12, -6, -10)
          else if x.a = 5 then (-12, -6, -17)
          else (-12, -6, -14)
        else if x.m = 7 then (0, -6, -2)
        else if x.m = 5 then
          if x.l = 5 then (-6, -6, -2)
          else (0, -6, -2)
        else (-12, -6, -2)
      else if x.r = 7 then
        if x.a = 6 then
          if x.m = 0 then
            if x.l = 7 then (-6, -6, -2)
            else (-1, -1, -2)
          else (-6, -6, -2)
        else if x.a = 7 then
          if x.m = 0 then
            if x.l = 5 then (0, 0, -2)
            else if x.l = 6 then (1, 1, -2)
            else (-5, -5, -2)
          else (-6, -6, -2)
        else if x.m = 0 then
          if x.l = 7 then (-6, -6, -2)
          else (-1, -1, -2)
        else if x.m = 5 then (-6, -6, -2)
        else if x.l = 5 then (-4, -4, -2)
        else (-6, -6, -2)
      else if x.r = 5 then
        if x.l = 7 then
          if x.m = 5 then (-4, -4, -2)
          else if x.m = 0 then (0, 0, -7)
          else if x.a = 5 then (-4, -6, -2)
          else (-4, -4, -2)
        else if x.l = 6 then
          if x.m = 5 then (-6, -6, -2)
          else if x.m = 0 then (-6, -6, -10)
          else (-4, -6, -2)
        else if x.a = 5 then (-6, -6, -8)
        else if x.m = 0 then (-6, -6, -10)
        else if x.m = 6 then (-4, -6, -2)
        else (-8, -6, -2)
      else if x.a = 5 then (-10, -10, -12)
      else if x.l = 6 then (-12, -12, -12)
      else (-14, -14, -12)
    else if x.c = 7 then (-12, -6, 0)
    else if x.r = 7 then
      if x.m = 6 then
        if x.a = 6 then
          if x.l = 4 ∨ x.l = 5 then (-18, -18, 4)
          else (-18, -18, 2)
        else (-18, -18, 2)
      else if x.m = 0 then (-18, -18, 0)
      else (-18, -18, 2)
    else if x.r = 6 then
      if x.a = 5 then
        if x.l = 7 then
          if x.m = 0 then (-12, -6, 0)
          else (-6, -6, 17)
        else (-6, -6, 13)
      else if x.m = 0 then (-12, -6, 0)
      else (-6, -6, 17)
    else if x.m = 0 then
      if x.l = 7 then (-11, -5, 1)
      else (-12, -6, 0)
    else (-6, -6, 9)

def peak (v : Slot) (p : Bool) :=
  if p then (heights v).2.1 else (heights v).1

def level (v : Slot) := (heights v).2.2

def nonfive (x : Slot) : ℕ := if five x then 0 else 1
def gap (x : Slot) : ℕ := if x.isNone then 1 else 0

def follows (x : Slot) (p : Bool) := if five x then p else !p

abbrev Fair (x y : Slot) :=
  weight x y - (level y - level x) ≤ 19 - 19 * (gap x : ℤ) ∧
  ∀ p : Bool, weight x y - (peak y (follows x p) - peak x p) ≤
    36 - 30 * (nonfive x : ℤ)

end Excess

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
