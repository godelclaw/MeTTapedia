import MettapediaFourColor.StraightPoleStaggerOpen
import MettapediaFourColor.LocalPortTernaryTwoGaps

/-!
# Link values with several large neighbours
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
open Port.Wheel Parallel Ternary

variable {n : ℕ}

abbrev AdjacentTops (g : Index 2 → ℕ) :=
  ∃ i, g i = 7 ∧ g (i+1) = 7

def LinkPrices (m : ℕ) (u : ℤ) (corner : Prop) : Prop :=
  (m = 2 → corner → 240 ≤ u) ∧ (m = 3 → 250 ≤ u) ∧
  (m = 4 → 265 ≤ u) ∧ (5 ≤ m → 300 ≤ u)

set_option maxRecDepth 32768 in
theorem seven_prices : ∀ a b c d e f : Fin 3,
    let g : Index 2 → ℕ := ![degreeTag a,degreeTag b,degreeTag c,
      degreeTag d,degreeTag e,degreeTag f,7]
    ¬ quadSeven g →
      (tops g = 2 → AdjacentTops g → 240 ≤ sharpQuote g) ∧
      (tops g = 3 → 250 ≤ sharpQuote g) ∧
      (tops g = 4 → 265 ≤ sharpQuote g) ∧ (5 ≤ tops g → 300 ≤ sharpQuote g) := by
  decide +kernel

end
end FourColor.Augment.Local.Straight.Surround
