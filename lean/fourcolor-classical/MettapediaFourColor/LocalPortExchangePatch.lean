import MettapediaFourColor.LocalPortExchangeRadius

/-!
# All conflicts are resolved within the chosen stars and two surrounding layers
-/
namespace FourColor.Augment.Local.Port.Vertex.Exchange
open SimpleGraph Mettapedia.GraphTheory.FourColor Relation
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

namespace Star
variable {W A : Type} {G : SimpleGraph W} {p q s : W → A}
  {o a b c : A} {x y i j u v : W} {K : W → Prop}

theorem fixed (h : ¬Support G p o b s i) : patch G p o b s i = p i := by
  rw [patch,ite_eq_right (fun k => h (.inl k)),ite_eq_right (fun k => h (.inr (.inl k))),
    ite_eq_right (fun k => h (.inr (.inr k)))]

theorem active_safe (ok : Offer G p o s) (h : Active p o b s i)
    (e : G.Adj i j) : patch G p o b s i ≠ patch G p o b s j := by
  rw [patch,ite_eq_left h,patch]
  split
  · next d => exact ok.apart e h.1 d.1
  split
  · exact h.2
  split
  · exact ok.moves i h.1
  next miss _ =>
    exact fun eq => miss ⟨eq ▸ h.2,i,h.1,e,eq⟩

theorem direct_safe (ok : Offer G p o s) (bo : b ≠ o)
    (h : Directly G p o b s i) (e : G.Adj i j) :
    patch G p o b s i ≠ patch G p o b s j := by
  rw [on_direct ok h,patch]
  split
  · next k => exact Ne.symm k.2
  split
  · next k => exact (ok.no_edge h.2 k.2 e).elim
  split
  · exact bo
  next miss => exact fun eq => miss ⟨eq.symm,i,e.symm,h⟩

theorem behind_safe (ok : Offer G p o s) (bo : b ≠ o)
    (ground : Ground G p o) (h : Behind G p o b s i) (e : G.Adj i j) :
    patch G p o b s i ≠ patch G p o b s j := by
  rw [on_behind bo h.1,ite_eq_left h]
  by_cases r : p j = o
  · rw [on_source ok bo r]
    split
    · next d =>
        obtain ⟨t,k,l⟩ := h.2
        exact (ok.no_edge ⟨j,r,e.symm,d.trans h.1.symm⟩ l.2 k).elim
    exact Ne.symm (ok.moves _ r)
  have w : p j ≠ b := by
    intro eq
    exact r (ground e.symm (eq.trans h.1.symm))
  rw [on_field r w]
  split
  · exact Ne.symm bo
  exact Ne.symm r

theorem safe (ok : Offer G p o s) (bo : b ≠ o) (ground : Ground G p o)
    (h : Support G p o b s i) (e : G.Adj i j) :
    patch G p o b s i ≠ patch G p o b s j := by
  rcases h with d|d|d
  · exact active_safe ok d e
  · exact direct_safe ok bo d e
  exact behind_safe ok bo ground d e

theorem localize (ok : Offer G p o s) (bo : b ≠ o) (ground : Ground G p o) :
    Localized G p o b s (patch G p o b s) := by
  refine ⟨?_,fun _ => on_source ok bo,?_,?_⟩
  · intro i j e
    by_cases h : Support G p o b s i
    · exact safe ok bo ground h e
    by_cases k : Support G p o b s j
    · exact Ne.symm (safe ok bo ground k e.symm)
    rw [fixed h,fixed k]
    intro eq
    have d := ground e eq
    have f := eq.symm.trans d
    have l : s i = b := Classical.byContradiction fun t => h (.inl ⟨d,t⟩)
    have r : s j = b := Classical.byContradiction fun t => k (.inl ⟨f,t⟩)
    exact ok.apart e d f (l.trans r.symm)
  · intro i g
    rw [on_behind bo g]; split <;> simp
  intro i g k
  rw [on_field g k]; split <;> simp

end Star

end
end FourColor.Augment.Local.Port.Vertex.Exchange
