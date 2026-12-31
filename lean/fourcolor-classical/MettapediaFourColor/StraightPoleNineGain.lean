import MettapediaFourColor.StraightPoleThree
import MettapediaFourColor.StraightPoleOverlapNine

/-!
# The remaining charge on large rims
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

include geo in
theorem outstanding_bound (h : StripRules R) : 12 ≤ outstanding G := by
  have eq : toll G = outstanding G := by
    apply Finset.sum_congr rfl
    intro z m
    unfold debit
    split
    next t =>
      exact debit_of_room z (small_lone geo h.toLastRules (Finset.mem_filter.mp m).2 t.1 t.2)
    rfl
  exact (shared_twelve geo h).trans_eq eq

end Incidence

end
end FourColor.Augment.Local.Straight.Surround
