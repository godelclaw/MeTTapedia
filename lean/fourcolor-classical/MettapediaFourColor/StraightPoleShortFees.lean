import MettapediaFourColor.StraightPoleHighFee

/-!
# The four short rim bounds
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Fintype W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c u : W}


open Port.Wheel Parallel Ternary

namespace Balance
open Station
open scoped Classical
variable {n : ℕ}

set_option maxRecDepth 32768
set_option Elab.async false

theorem seven_check : ∀ a b c d e f : Fin 3,
    let g : Index 2 → ℕ := ![degreeTag a,degreeTag b,degreeTag c,degreeTag d,degreeTag e,degreeTag f,7]
    204 < sevenBill g → quadSeven g ∨ (g 0 ≠ 7 ∧ (cornerSeven g ∨ twoGaps g)) := by
  decide +kernel

theorem eight_check : ∀ a b c d e f g h : Bool,
    let w : Index 3 → ℕ := ![readFlag a,readFlag b,readFlag c,readFlag d,
      readFlag e,readFlag f,readFlag g,readFlag h]
    292 < facing w → rimQuote w ≤ 225 := by
  decide +kernel

theorem marked_check : ∀ a b c d e f g : Bool,
    let w : Index 3 → ℕ := ![readFlag a,readFlag b,readFlag c,readFlag d,
      readFlag e,readFlag f,readFlag g,7]
    292 < facing w → rimQuote w ≤ 225 := by
  decide +kernel

theorem nine_check : ∀ a b c d e f g h i : Bool,
    let w : Index 4 → ℕ := ![readFlag a,readFlag b,readFlag c,readFlag d,
      readFlag e,readFlag f,readFlag g,readFlag h,readFlag i]
    380 < facing w → rimQuote w ≤ 225 := by
  decide +kernel

end Balance

end
end FourColor.Augment.Local.Straight.Surround
