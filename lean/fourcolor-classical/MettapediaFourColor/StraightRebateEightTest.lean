import MettapediaFourColor.StraightRebateHigh
import MettapediaFourColor.StraightAngleRows

/-!
# The eight-direction price with a high endpoint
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

set_option maxRecDepth 32768
set_option Elab.async false

abbrev fan (f : Index 3 → ℕ) :=
  f 0 = 5 ∧ f 1 = 5 ∧ f 2 = 5 ∧
  ((f 3 = 5 ∧ f 4 = 5) ∨ (f 3 = 5 ∧ f 4 = 6 ∧ f 5 = 5) ∨
    (f 3 = 6 ∧ f 4 = 5 ∧ f 5 = 5) ∨ (f 3 = 6 ∧ f 4 = 6 ∧ f 5 = 5))

abbrev closedEight (g : Index 3 → ℕ) :=
  tripleEnds g ∨ (g 0 ≠ 7 ∧ (eightGaps g ∨ longPass g ∨ splitPass g)) ∨
    (∃ i : Index 3, fan (fun j => g (j+i)) ∨ fan (fun j => g (i-j)))

set_option maxHeartbeats 5500000 in
-- A high neighbour is last. Other high neighbours remain unrestricted.
theorem check_eight : ∀ a b c d e f g : Fin 3,
    let w : Index 3 → ℕ :=
      ![degreeTag a,degreeTag b,degreeTag c,degreeTag d,degreeTag e,degreeTag f,degreeTag g,7]
    10968 < plain w → closedEight w := by decide +kernel

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated.Rebate
