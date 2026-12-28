import MettapediaFourColor.LocalPortTernaryBranchArc
import MettapediaFourColor.LocalPortArcReverseMove
import MettapediaFourColor.StraightPoleStagger

/-!
# Both sides of the short and long runs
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

open Fin.NatCast

theorem gap_reflect : Arc.Mirror gapLeft gapRight := by
  constructor
  decide +kernel

theorem gapRight_long : Arc.Via gapRight 3 :=
  gap_reflect.via (by decide +kernel) gapLeft_long

theorem gapRight_short : Arc.Via gapRight 6 :=
  gap_reflect.via (by decide +kernel) gapLeft_short

def gapPlan (i : Index 2) : Layout 2 10 := if i = 2 then gapLeft else gapRight

theorem gap_verified (i : Index 2) (pos : i = 2 ∨ i = 3) :
    let O := gapPlan i
    Arc.Span O ∧ ∀ j : Index 2, j = i ∨ j = i+1 →
      let u := Row.count O.width j.val
      0 < u ∧ u < 8 ∧ Arc.Via O u := by
  rcases pos with rfl|rfl
  · refine ⟨gapLeft_span,?_⟩
    rintro j (rfl|rfl)
    · exact ⟨by decide +kernel,by decide +kernel,gapLeft_short⟩
    exact ⟨by decide +kernel,by decide +kernel,gapLeft_long⟩
  refine ⟨gapRight_span,?_⟩
  rintro j (rfl|rfl)
  · exact ⟨by decide +kernel,by decide +kernel,gapRight_long⟩
  exact ⟨by decide +kernel,by decide +kernel,gapRight_short⟩

end
end FourColor.Augment.Local.Straight.Surround
