import MettapediaFourColor.StraightPoleLinkCharge
import MettapediaFourColor.LocalPortTernaryEveryOtherNine
import MettapediaFourColor.LocalPortTernaryTripleNine

/-!
# Low weighted nonagons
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
theorem nine_cost : ∀ a b c d e f g h i : Bool,
    let w : Index 4 → ℕ := ![readFlag a,readFlag b,readFlag c,readFlag d,
      readFlag e,readFlag f,readFlag g,readFlag h,readFlag i]
    rimQuote w ≤ 225 → Marks splitNine w ∨ Marks tripleNine w ∨ Marks everyOtherNine w := by
  decide +kernel

end
end FourColor.Augment.Local.Straight.Surround
