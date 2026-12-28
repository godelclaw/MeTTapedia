import MettapediaFourColor.StraightPoleLinkCharge
import MettapediaFourColor.LocalPortTernaryEightGaps
import MettapediaFourColor.LocalPortTernaryEveryOtherEight
import MettapediaFourColor.LocalPortTernaryDistantEight

/-!
# Low weighted octagons
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
open Port.Wheel Parallel Ternary

variable {n : ℕ}

set_option maxRecDepth 32768 in
theorem eight_cost : ∀ a b c d e f g h : Bool,
    let w : Index 3 → ℕ := ![readFlag a,readFlag b,readFlag c,readFlag d,
      readFlag e,readFlag f,readFlag g,readFlag h]
    rimQuote w ≤ 225 → Marks mirrorEight w ∨ Marks splitEight w ∨
      Marks alternatingEight w ∨ Marks offsetEight w ∨
      Marks everyOtherEight w ∨ Marks distantEight w := by
  decide +kernel

abbrev tripleEnds (w : Index 3 → ℕ) :=
  ∃ j, ∀ i : Index 3, i ≠ 0 → i ≠ 4 → w (j+i) = 5

set_option maxRecDepth 32768 in
theorem exposed_eight_cost : ∀ a b c d e f g : Bool,
    let w : Index 3 → ℕ := ![readFlag a,readFlag b,readFlag c,readFlag d,
      readFlag e,readFlag f,readFlag g,7]
    rimQuote w ≤ 225 → tripleEnds w ∨ eightGaps w := by
  decide +kernel

end
end FourColor.Augment.Local.Straight.Surround
