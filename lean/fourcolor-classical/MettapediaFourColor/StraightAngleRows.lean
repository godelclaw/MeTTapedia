import MettapediaFourColor.StraightAngleHigh

/-!
# Upper bounds on the short large rims
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Port.Wheel Parallel Ternary

def forced (w : Index 2 → ℕ) (j : Index 2) := decide (w (j-1-1) = 5 ∨ w (j+1+1) = 5)
def sevenCost (w : Index 2 → ℕ) := ∑ i, unitAt w i (forced w i)
def shared (w : Index 2 → ℕ) (j : Index 2) := ∑ i, unitAt w i (decide (i = j))

/-- The gap between two small ends admits three or four intervening vertices. -/
abbrev toll (w : Index 2 → ℕ) :=
  w 0 = 5 ∧ w 1 = 6 ∧ w 2 ≤ 6 ∧ ((w 3 = 6 ∧ w 4 = 5) ∨
    (w 3 ≤ 6 ∧ (w 2 = 6 ∨ w 3 = 6) ∧ w 4 = 6 ∧ w 5 = 5))

def sevenCap (k : ℕ) : ℤ := if 3 ≤ k then 75 else 80

/-- In each of these rows the bound can only be exceeded if
the indicated five or pair of fives has no other large neighbour. -/
abbrev forks (f : Index 2 → ℕ) (cut : ℤ) :=
  (f 0 = 6 ∧ f 1 = 6 ∧ f 2 = 5 ∧ f 3 = 5 ∧ f 4 = 6 ∧ f 5 = 6 ∧
      shared f 2 ≤ cut ∧ shared f 3 ≤ cut) ∨
  (f 0 = 5 ∧ f 1 = 6 ∧ f 2 = 6 ∧ f 3 = 5 ∧ f 4 = 6 ∧ f 5 = 6 ∧
      shared f 3 ≤ cut) ∨
  (f 0 = 6 ∧ f 1 = 6 ∧ f 2 = 5 ∧ f 3 = 6 ∧ f 4 = 6 ∧ f 5 = 5 ∧
      shared f 2 ≤ cut)

set_option maxRecDepth 32768
set_option Elab.async false

theorem seven_check : ∀ a b c d e f : Fin 3,
    let g : Index 2 → ℕ :=
      ![degreeTag a,degreeTag b,degreeTag c,degreeTag d,degreeTag e,degreeTag f,7]
    sevenCap (tops g) < sevenCost g →
      quadSeven g ∨ lands g ∨
        (g 0 ≠ 7 ∧ (cornerSeven g ∨ twoGaps g ∨ shortPass g)) ∨
          forks g (sevenCap (tops g)) ∨ toll g ∨ toll (fun i => g (5-i)) := by
  decide +kernel

theorem eight_check : ∀ a b c d e f g h : Bool,
    let w : Index 3 → ℕ := ![readFlag a,readFlag b,readFlag c,readFlag d,
      readFlag e,readFlag f,readFlag g,readFlag h]
    120 < row w → Marks mirrorEight w ∨ Marks splitEight w ∨
      Marks alternatingEight w ∨ Marks offsetEight w ∨ Marks everyOtherEight w ∨
      Marks distantEight w ∨ Marks pairedShort w ∨ Marks pairedLong w := by
  decide +kernel

theorem marked_check : ∀ a b c d e f g : Bool,
    let w : Index 3 → ℕ := ![readFlag a,readFlag b,readFlag c,readFlag d,
      readFlag e,readFlag f,readFlag g,7]
    120 < row w → tripleEnds w ∨ eightGaps w ∨ longPass w ∨ splitPass w := by
  decide +kernel

theorem nine_check : ∀ a b c d e f g h i : Bool,
    let w : Index 4 → ℕ := ![readFlag a,readFlag b,readFlag c,readFlag d,
      readFlag e,readFlag f,readFlag g,readFlag h,readFlag i]
    160 < row w → Marks splitNine w ∨ Marks tripleNine w ∨ Marks everyOtherNine w ∨
      Marks pairedNear w ∨ Marks pairedFar w := by
  decide +kernel


end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle
