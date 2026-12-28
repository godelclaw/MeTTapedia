import MettapediaFourColor.StraightPoleRimPairing
import MettapediaFourColor.LocalPortTernaryRunTen

/-!
# The six free positions of a decagon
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

open Port.Dual.Moment Fin.NatCast

namespace Incidence

set_option maxRecDepth 8192 in
theorem decagon_words :
    ∀ a b c d e f : Bool,
      let v : Index 5 → Bool := ![true,true,true,true,a,b,c,d,e,f]
      let cost := (Finset.univ.filter fun i => v i = true).card +
        (Finset.univ.filter fun i => v i = true ∧ v (i+2) ≠ true).card
      (∀ i, v i = true → v (i+2) = true → v (i+1) = true) →
      (∃ i : Index 5, ∀ j : Index 5, runTen.width j = 1 → v (i-j) = true) ∨
        (cost ≤ 9 ∧ ∀ i, v (i-2) ≠ true → v (i-1) ≠ true → v i ≠ true →
          v (i+1) ≠ true → v (i+2) ≠ true → cost ≤ 7) := by
  decide +kernel

end Incidence

end
end FourColor.Augment.Local.Straight.Surround
