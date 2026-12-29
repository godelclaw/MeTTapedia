import MettapediaFourColor.LocalPortExchangeContact

/-!
# Three whole-component stages and the free colour
-/
namespace FourColor.Augment.Local.Port.Vertex.Exchange
open SimpleGraph Mettapedia.GraphTheory.FourColor Relation
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

open Dual.Moment Shift
namespace Turn

variable {W : Type} {G : SimpleGraph W} {p : W → Ink} {m u v w i j : W}
  {a b : Ink} {B C : W → Prop}

variable (d : Contact G p m u v w a b B C)
include d

theorem Contact.on_second (i) (h : B i) :
    first p u v a i = 0 ∨ first p u v a i = a + b := by
  by_cases e : i = u
  · exact .inl (e.symm ▸ d.on_tip)
  have f : i ≠ v := fun eq => d.apart (eq ▸ h)
  rw [first,untouched (show ¬segment u v i from not_or.mpr ⟨e,f⟩)]
  exact d.second i h e

theorem Contact.sealed_second : Sealed G (first p u v a) B (a + b) := by
  intro i j e h k
  by_cases vj : j = v
  · subst j
    rw [d.on_mate]
    rcases d.on_second i h with eq|eq
    · rw [eq,zero_add]
      exact fun he => d.basis.right (add_left_cancel ((add_zero a).trans he)).symm
    rw [eq]
    exact fun he => d.basis.left (add_left_cancel (he.trans (add_zero _).symm))
  have side := d.rim e h k vj
  have off : ¬segment u v j := not_or.mpr ⟨fun eq => k (eq.symm ▸ d.here),vj⟩
  have same : first p u v a j = p j := untouched off
  rw [same]
  by_cases ui : i = u
  · rw [ui,d.on_tip,zero_add]
    exact side.1 ui
  have vi : i ≠ v := fun eq => d.apart (eq ▸ h)
  have keep : first p u v a i = p i := untouched (not_or.mpr ⟨ui,vi⟩)
  rw [keep]
  exact side.2 ui

theorem Contact.sealed_last : Sealed G (next p u v a b B) C b := by
  intro i j e h k
  obtain ⟨n,f⟩ := d.edge e h k
  rw [d.on_last i h]
  by_cases y : B j
  · have v := f.1 y
    rw [next,changed y,first,untouched n,v,(ink_zero _ _).mpr rfl,add_zero]
    intro eq
    rcases d.last i h with u|u
    · exact d.basis.diff (u.symm.trans eq)
    exact d.basis.left (add_right_cancel (u.symm.trans (eq.trans (zero_add b).symm)))
  rw [next,untouched y,first,untouched n]
  exact f.2 y

theorem Contact.gap_ink : third p u v a b B C m = b := by
  obtain ⟨z,k,h⟩ := d.off_gap
  rw [third,untouched h,next,untouched k,first,untouched z,d.gap]

theorem Contact.available (e : G.Adj m j) : third p u v a b B C j ≠ a := by
  obtain ⟨n,h⟩ := d.gate e
  by_cases cj : C j
  · have t := h.1 cj
    rw [third,changed cj,d.on_last j cj,t]
    exact fun eq => d.basis.right (add_left_cancel (eq.trans (add_zero a).symm))
  have k := h.2 cj
  rw [third,untouched cj,next]
  by_cases bj : B j
  · rw [changed bj]
    rcases d.on_second j bj with t|t
    · rw [t,zero_add]
      exact fun eq => d.basis.right (add_left_cancel (eq.trans (add_zero a).symm))
    rw [t,(ink_zero _ _).mpr rfl]
    exact d.basis.left.symm
  have uj : j ≠ u := fun eq => bj (eq.symm ▸ d.here)
  rw [untouched bj,first,untouched (show ¬segment u v j from not_or.mpr ⟨uj,n⟩)]
  exact k.resolve_left uj

end Turn

end
end FourColor.Augment.Local.Port.Vertex.Exchange
