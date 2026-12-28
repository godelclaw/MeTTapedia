import MettapediaFourColor.StraightPolePairSurplus

/-!
# A shared middle pentagon also shares at least one of its flanks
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

variable {c d u : W}

include geo in
theorem triple_surplus (guard : Protected G) (high : 7 ≤ G.degree a) (lone : ¬Touch G a)
    (ap : G.Adj a p) (ay : G.Adj a y) (aq : G.Adj a q) (ne : p ≠ q)
    (yp : G.Adj y p) (yq : G.Adj y q) (dp : G.degree p = 5)
    (dy : G.degree y = 5) (dq : G.degree q = 5) :
    5 ≤ save G p ∨ 5 ≤ save G q := by
  obtain ⟨b,yb,hb,ab⟩ : ∃ b, G.Adj y b ∧ 7 ≤ G.degree b ∧ a ≠ b := by
    obtain ⟨b,c,bc,yb,hb,yc,hc⟩ := guard high ap ay aq yp yq ne dp (by omega) dq
    by_cases h : a = b
    · exact ⟨c,yc,hc,h.symm ▸ bc⟩
    exact ⟨b,yb,hb,h⟩
  by_cases pb : G.Adj p b
  · exact .inl ((joint_loss ⟨a,b,ab,ap.symm,high,pb,hb⟩).trans loss_le_save)
  have qb := far_touches geo dy ay.symm yp yq yb ap aq ne ab.symm
    (fun e => lone ⟨b,e,hb⟩) pb
  exact .inr ((joint_loss ⟨a,b,ab,aq.symm,high,qb,hb⟩).trans loss_le_save)

end
end FourColor.Augment.Local.Straight.Surround
