import MettapediaFourColor.StraightCreditRates
import MettapediaFourColor.LocalPortTernarySplitPass
import MettapediaFourColor.LocalPortTernaryPairedNear
import MettapediaFourColor.LocalPortTernaryPairedFar

/-!
# The remaining bills on the short rims
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R)

open Port.Wheel Parallel Ternary
namespace Credit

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
    57 + allowance (tops g) < charge.atSeven g →
      quadSeven g ∨ lands g ∨
        (g 0 ≠ 7 ∧ (cornerSeven g ∨ twoGaps g ∨ shortPass g)) ∨
          forks g (57 + allowance (tops g)) := by
  decide +kernel

theorem eight_check : ∀ a b c d e f g h : Bool,
    let w : Index 3 → ℕ := ![readFlag a,readFlag b,readFlag c,readFlag d,
      readFlag e,readFlag f,readFlag g,readFlag h]
    176 < charge.onRow w → Marks mirrorEight w ∨ Marks splitEight w ∨
      Marks alternatingEight w ∨ Marks offsetEight w ∨ Marks everyOtherEight w ∨
      Marks distantEight w ∨ Marks pairedShort w ∨ Marks pairedLong w := by
  decide +kernel

theorem marked_check : ∀ a b c d e f g : Bool,
    let w : Index 3 → ℕ := ![readFlag a,readFlag b,readFlag c,readFlag d,
      readFlag e,readFlag f,readFlag g,7]
    176 < charge.onRow w → tripleEnds w ∨ eightGaps w ∨ longPass w ∨ splitPass w := by
  decide +kernel

theorem nine_check : ∀ a b c d e f g h i : Bool,
    let w : Index 4 → ℕ := ![readFlag a,readFlag b,readFlag c,readFlag d,
      readFlag e,readFlag f,readFlag g,readFlag h,readFlag i]
    233 < charge.onRow w → Marks splitNine w ∨ Marks tripleNine w ∨ Marks everyOtherNine w ∨
      Marks pairedNear w ∨ Marks pairedFar w := by
  decide +kernel


end Credit

end
end FourColor.Augment.Local.Straight.Surround.Pay
