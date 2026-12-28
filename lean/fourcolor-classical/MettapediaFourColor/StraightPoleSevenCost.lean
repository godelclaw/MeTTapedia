import MettapediaFourColor.StraightPoleLinkCharge
import MettapediaFourColor.LocalPortTernaryTwoGaps

/-!
# The only tight link at a seven
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
open Port.Wheel Parallel Ternary

variable {n : ℕ}

def sevenBeat (i : Index 2) : ℕ := if i = 1 ∨ i = 4 then 7 else 5

def degreeTag (v : Fin 3) : ℕ := v.val + 5

abbrev Stagger (g : Index 2 → ℕ) :=
  ∃ j, ∀ i, g (j+i) = sevenBeat i

set_option maxRecDepth 32768 in
theorem seven_cost : ∀ a b c d e f : Fin 3,
    let g : Index 2 → ℕ := ![degreeTag a,degreeTag b,degreeTag c,degreeTag d,degreeTag e,degreeTag f,7]
    sharpQuote g ≤ 225 →
      quadSeven g ∨ (g 0 ≠ 7 ∧ (cornerSeven g ∨ twoGaps g)) ∨
      (225 ≤ sharpQuote g ∧ Stagger g) := by
  decide +kernel

end
end FourColor.Augment.Local.Straight.Surround
