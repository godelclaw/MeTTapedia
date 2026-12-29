import MettapediaFourColor.LocalPortExchangeBarrier
import MettapediaFourColor.LocalPortExchangeLeast

/-!
# A least repair for freely varying requests outside the prescribed set
-/
namespace FourColor.Augment.Local.Port.Vertex.Exchange
open SimpleGraph Mettapedia.GraphTheory.FourColor Relation
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

namespace Star
variable {W A : Type} {G : SimpleGraph W} {p q s : W → A}
  {o a b c : A} {x y i j u v : W} {K : W → Prop}

theorem Assign.moves (h : Assign p o a b c K s) (r : Palette o a b c) :
    ∀ i, p i = o → s i ≠ o := by
  intro i f
  by_cases t : K i
  · rw [(h i f).1 t]; exact r.first
  rcases (h i f).2 t with e|e
  · rw [e]; exact r.last
  rw [e]; exact r.spare

theorem follows (h : Assign p o a b c K s) (r : Offer G p o s)
    (u : Active p o b (send G p o a b c K) i) : s i = send G p o a b c K i := by
  have t := h i u.1
  unfold send
  split
  · next d => exact t.1 d
  split
  · next d => exact r.driven h d
  next f g => exact (u.2 (by rw [send,ite_eq_right f,ite_eq_right g])).elim

/-- Among all the local repairs with the same exceptional set and
choice at y, one changes a subset of the sites changed by any other. -/
theorem least (picks : Palette o a b c) (d : Fault G p o x y)
    (start : K x) (stop : ¬K y) (miss : ¬Barrier G p o a b c K y) :
    ∃ t q, Assign p o a b c K t ∧ t y = b ∧ Localized G p o b t q ∧
      ∀ s w, Assign p o a b c K s → Localized G p o b s w →
        ∀ i, q i ≠ p i → w i ≠ p i := by
  obtain ⟨r,e⟩ := delivered picks d start stop miss
  refine ⟨_,_,send_assign,e,localize r picks.last d.ground,?_⟩
  intro s w h u i changed
  have m := h.moves picks
  have act := u.offer m
  exact u.needed m picks.last (((changes r picks.last d.ground).mp changed).mono
    fun _ => follows h act)

theorem localized_iff (picks : Palette o a b c) (d : Fault G p o x y)
    (start : K x) (stop : ¬K y) :
    (∃ t q, Assign p o a b c K t ∧ t y = b ∧ Localized G p o b t q) ↔
      ¬Barrier G p o a b c K y := by
  constructor
  · rintro ⟨t,q,h,l,w⟩
    exact (w.offer (h.moves picks)).opened h l picks.extra
  intro n
  obtain ⟨t,q,h,l,w,_⟩ := least picks d start stop n
  exact ⟨t,q,h,l,w⟩

end Star

end
end FourColor.Augment.Local.Port.Vertex.Exchange
