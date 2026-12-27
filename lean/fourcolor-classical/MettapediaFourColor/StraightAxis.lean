import MettapediaFourColor.LocalPortAxesChoose
import MettapediaFourColor.StraightBalanceGain

/-!
# An axis selects a strip with both colour identifications
-/
namespace FourColor.Augment.Local.Straight
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

open SimpleGraphDartRotation
open FourColor.Augment.Local.Port
attribute [local instance] Classical.propDecidable
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {V : Type} {G : SimpleGraph V} {n : ℕ}

open Port.Dual Port.Dual.Moment
variable {R : Data G} {x h : V} {z : Fin 6 → V} {p : V → Ink}

/-- A paired start in a prescribed field. Its geometry and both
equalities must come from the same oriented contact. -/
def Selected (R : Data G) (x h : V) (p : V → Ink) :=
  ∃ (s : Strip G 1) (t : s.Seat), s.c 0 = x ∧ s.c 1 = h ∧ s.Facing R ∧
    Vertex.Proper s.opened p ∧ (s.window t).Paired p

theorem from_axis [Finite V] [G.LocallyFinite] (geo : WheelGeometricDomain.Data R)
    (row : RimAt R h z) (six : G.degree h = 6) {i : Fin 6} (five : G.degree (z i) = 5)
    (ok : Vertex.Proper (erase G (· = h)) p) (e : Axes.Axis (p ∘ z) i) :
    Selected R (z i) h p := by
  obtain ⟨s,a,b,t,l,r⟩ := oriented_contact geo five six (row.spoke i).symm
  have facing : s.Facing R := by
    constructor
    · rwa [a,b]
    rwa [a,b]
  have equal := Axes.order_eq (row.add i) r (by simp)
  have f : Axes.Axis (p ∘ fun k => z (k+i)) 0 := by
    simpa only [Axes.Axis,Function.comp_apply,zero_add,add_comm i] using e
  rw [equal] at f
  refine ⟨s,t,a,b,facing,?_,f⟩
  intro u v edge
  apply ok
  exact ⟨fun eq => edge.2.1 1 le_rfl (eq.trans b.symm).symm,
    fun eq => edge.2.2 1 le_rfl (eq.trans b.symm).symm,edge.1⟩

theorem Selected.quotient (sel : Selected R x h p) :
    ∃ (s : Strip G 1) (_ : s.Seat) (q : s.Label → Ink), s.c 0 = x ∧ s.c 1 = h ∧
      Vertex.Proper s.quotient q ∧ ∀ i, s.Off i → q (s.label i) = p i := by
  obtain ⟨s,t,a,b,_,ok,pair⟩ := sel
  obtain ⟨q,good,agree⟩ := Strip.refold t ok pair
  exact ⟨s,t,q,a,b,good,agree⟩

end
end FourColor.Augment.Local.Straight
