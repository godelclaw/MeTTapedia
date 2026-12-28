import MettapediaFourColor.StraightPoleWingTotal

/-!
# A global restriction on the recipients of pentagon votes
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

namespace EndCount
open scoped Classical

/-- Only geometric data on the dual enters these inequalities. -/
structure WingBudget (G : SimpleGraph W) [G.LocallyFinite] : Prop where
  cost : 2 * (LargeFaces G).card + excess G ≤ 3 * tollTotal G
  total : 180 + excess G + 6 * isolated G ≤
    7 * (LargeFaces G).card + 6 * (sixTotal G + hotLoss G)

include geo in
theorem wing_budget (quiet : QuietWings G) (req : Required G) : WingBudget G := by
  have t := saved geo quiet
  have u := req.high
  exact ⟨t,by omega⟩

theorem wing_groups (req : Required G) (bill : WingBudget G) (contact : LowContact G) :
    26 ≤ (LargeFaces G).card ∧
    ∃ I ⊆ active G, Separate G I ∧ Divided G I ∧ 10 ≤ I.card := by
  obtain ⟨hz,hx⟩ := no_extra contact
  have u := toll_le_twice G
  obtain ⟨high,I,sub,sep,spaced,b⟩ := req
  obtain ⟨t,f⟩ := bill
  refine ⟨by omega,I,sub.trans (Finset.filter_subset _ _),sep,?_,by omega⟩
  exact fun s conn five => spaced s conn five fun _ x => quiet contact (five _ x)

end EndCount

end
end FourColor.Augment.Local.Straight.Surround
