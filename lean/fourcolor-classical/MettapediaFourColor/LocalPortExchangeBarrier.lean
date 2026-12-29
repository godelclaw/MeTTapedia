import MettapediaFourColor.LocalPortExchangePivot

/-!
# A complete path test with any number of exceptional requests
-/
namespace FourColor.Augment.Local.Port.Vertex.Exchange
open SimpleGraph Mettapedia.GraphTheory.FourColor Relation
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

namespace Star
variable {W A : Type} {G : SimpleGraph W} {p q s : W → A}
  {o a b c : A} {x y i j u v : W} {K : W → Prop}

structure Palette (o a b c : A) : Prop where
  first : a ≠ o
  last : b ≠ o
  spare : c ≠ o
  apart : a ≠ b
  extra : b ≠ c

theorem delivered (picks : Palette o a b c) (d : Fault G p o x y)
    (start : K x) (stop : ¬K y) (miss : ¬Barrier G p o a b c K y) :
    Offer G p o (send G p o a b c K) ∧ send G p o a b c K y = b := by
  have ends : send G p o a b c K y = b := by
    rw [send,ite_eq_right stop,ite_eq_right (fun h => miss ⟨_,h,.inl rfl⟩)]
  have first : send G p o a b c K x = a := ite_eq_left start
  have diff : send G p o a b c K x ≠ send G p o a b c K y := by
    rw [first,ends]; exact picks.apart
  refine ⟨⟨?_,fun _ _ => d.split diff,
    send_clear d.ground picks.first picks.last picks.spare miss⟩,ends⟩
  intro i _
  unfold send
  split
  · exact picks.first
  split
  · exact picks.spare
  exact picks.last

/-- The witness is a complete colouring of the original graph.
The exceptional set K is arbitrary, provided it separates the two ends. -/
theorem pivot_exact (picks : Palette o a b c) (d : Fault G p o x y)
    (start : K x) (stop : ¬K y) :
    (∃ q, Realizes G p o q q ∧ Assign p o a b c K q ∧ q y = b) ↔
      ¬Barrier G p o a b c K y := by
  constructor
  · rintro ⟨q,r,h,k⟩
    refine (r.offer ?_).opened h k picks.extra
    intro i f
    by_cases t : K i
    · rw [(h i f).1 t]; exact picks.first
    rcases (h i f).2 t with e|e
    · rw [e]; exact picks.last
    rw [e]; exact picks.spare
  intro h
  obtain ⟨r,e⟩ := delivered picks d start stop h
  let u := r.realize d.ground
  refine ⟨_,⟨u.proper,fun _ _ => rfl,u.spare⟩,?_,(u.source _ d.finish).trans e⟩
  intro i w
  rw [u.source _ w]
  exact send_assign i w

end Star

end
end FourColor.Augment.Local.Port.Vertex.Exchange
