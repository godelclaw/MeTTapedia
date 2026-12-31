import MettapediaFourColor.StraightRebateHigh
import MettapediaFourColor.StraightIsolatedForbid
import MettapediaFourColor.StraightPoleWheelTen

/-!
# Last short rows with at most one high neighbour
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated.Rebate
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

open View

open Incidence
set_option maxRecDepth 32768
set_option Elab.async false

def flags {n : ℕ} (f : Index n → ℕ) (i : Index n) := decide (f i ≠ 5)

set_option maxHeartbeats 3200000 in
-- Read only the low degrees.
theorem alone7 : ∀ a b c d e f g : Bool,
    let f : Index 2 → ℕ :=
      ![readFlag a,readFlag b,readFlag c,readFlag d,readFlag e,
        readFlag f,readFlag g]
    Transfer.crowded (flags f) = false → plain f ≤ 7128 := by
  decide +kernel

set_option maxHeartbeats 3200000 in
-- Read only the low degrees.
theorem alone8 : ∀ a b c d e f g h : Bool,
    let f : Index 3 → ℕ :=
      ![readFlag a,readFlag b,readFlag c,readFlag d,readFlag e,
        readFlag f,readFlag g,readFlag h]
    Transfer.crowded (flags f) = false → plain f ≤ 10968 := by
  decide +kernel

set_option maxHeartbeats 3200000 in
-- Read only the low degrees.
theorem alone9 : ∀ a b c d e f g h i : Bool,
    let f : Index 4 → ℕ :=
      ![readFlag a,readFlag b,readFlag c,readFlag d,readFlag e,
        readFlag f,readFlag g,readFlag h,readFlag i]
    Transfer.crowded (flags f) = false → plain f ≤ 14808 := by
  decide +kernel

set_option maxHeartbeats 3200000 in
-- Read only the low degrees.
theorem alone10 : ∀ a b c d e f g h i j : Bool,
    let f : Index 5 → ℕ :=
      ![readFlag a,readFlag b,readFlag c,readFlag d,readFlag e,
        readFlag f,readFlag g,readFlag h,readFlag i,readFlag j]
    Transfer.covered book10 (flags f) = false → plain f ≤ 18648 := by
  decide +kernel

set_option maxHeartbeats 3200000 in
-- Read only the low degrees before the high neighbour.
theorem last9 : ∀ a b c d e f g h : Bool,
    let f : Index 4 → ℕ :=
      ![readFlag a,readFlag b,readFlag c,readFlag d,readFlag e,
        readFlag f,readFlag g,readFlag h,7]
    plain f ≤ 14808 := by
  decide +kernel

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated.Rebate
