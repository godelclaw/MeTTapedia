import MettapediaFourColor.StraightRebateHigh
import MettapediaFourColor.StraightAngleRows

/-!
# The seven-direction bound with one possible private pentagon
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

abbrev twin (f : Index 2 → ℕ) :=
  f 0 = 5 ∧ f 1 = 5 ∧ f 2 = 6 ∧ f 3 = 6 ∧ f 4 = 5

abbrev apart (f : Index 2 → ℕ) :=
  f 0 = 5 ∧ f 1 = 6 ∧ f 2 = 6 ∧ f 4 = 6

abbrev flank (f : Index 2 → ℕ) (j : Index 2) :=
  f (2+j) = 5 ∨ f (5+j) = 5 ∨ apart (fun i => f ((i+4)+j)) ∨ apart (fun i => f ((3-i)+j))

def annotate (f : Index 2 → ℕ) (j i : Index 2) :=
  if i = j ∧ f i = 5 then 3 else f i

abbrev closedSeven (g : Index 2 → ℕ) :=
  quadSeven g ∨ lands g ∨ (g 0 ≠ 7 ∧ (cornerSeven g ∨ twoGaps g ∨ shortPass g)) ∨
    toll g ∨ toll (fun i => g (5-i)) ∨
    (∃ i : Index 2, twin (fun j => g (j+i)) ∨ twin (fun j => g (i-j)))

set_option maxHeartbeats 4200000 in
-- A high neighbour is last. Only the marked position can be private.
theorem check_seven : ∀ a b c d e f : Fin 3,
    let g : Index 2 → ℕ :=
      ![degreeTag a,degreeTag b,degreeTag c,degreeTag d,degreeTag e,degreeTag f,7]
    closedSeven g ∨ ∀ j : Index 2, (g j = 5 ∨ j = 6) →
      (g j = 5 → ¬flank g j) → tagged g (annotate g j) ≤ 7128 := by decide +kernel

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated.Rebate
