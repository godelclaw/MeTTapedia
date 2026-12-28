import MettapediaFourColor.StraightPoleCrowdedSupply
import MettapediaFourColor.StraightPoleSplitFloor

/-!
# The two gaps at a crowded heptagon are large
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

open GeometricWheelIndependentHats (seam)
open Fin.NatCast

open Port.Dual

variable (h : Guards R)

include geo h in
theorem another_gap (da : G.degree a = 7) (ab : G.Adj a b) :
    ∃ x, G.Adj a x ∧ b ≠ x ∧ G.degree x ≠ 5 := by
  obtain ⟨d,rfl,rfl⟩ := present_end geo ab da
  have hub : G.degree d.fst = 2 + 5 := da
  by_contra! no
  apply h.shut
  apply four_window geo d hub 1
  intro i lo hi
  refine no _ (petal_adjacent R d _) ?_
  intro eq
  have same := neg_injective (petal_injective R d geo.cyclic hub eq)
  have := add_left_cancel (show (1 : Index 2) + 0 = 1 + i by rw [add_zero]; exact same)
  subst i
  exact (by decide : ¬1 ≤ (0 : Index 2).val) lo

theorem single_six {f : Index 2 → ℕ} (j : Index 2) (middle : j = 2 ∨ j = 3)
    (low : ∀ i, i ≠ Arc.last 2 → i ≠ j → f i = 5)
    (six : f j = 6) : OpenRow f := by
  rcases middle with rfl|rfl
  · apply open_by_width 7 ![1,1,2,1,1,1,0] (by decide) (by decide) (by decide)
    · intro i hi
      by_cases e : i = 2
      · subst i; exact six
      rw [low i hi e]
      fin_cases i <;> first | rfl | contradiction
    exact by decide +kernel
  apply open_by_width 7 ![1,1,1,2,1,1,0] (by decide) (by decide) (by decide)
  · intro i hi
    by_cases e : i = 3
    · subst i; exact six
    rw [low i hi e]
    fin_cases i <;> first | rfl | contradiction
  exact by decide +kernel

end
end FourColor.Augment.Local.Straight.Surround
