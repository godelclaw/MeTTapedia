import MettapediaFourColor.LocalPortSideSpacing

/-!
# Geometric supply by spacing

A forced corner is retained and every choice facing it is
excluded. Otherwise at least two corners remain, and at most
one can be blocked by any proposed choice on another triangle.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Corners
open SimpleGraph Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {U : Type} [Fintype U] {H : SimpleGraph U}
  {x y z : U}

variable {B : U → Prop}

theorem compatible (sp : Sparse H) (spc : Spacing H B) : Supported (H := H) (keep B) := by
  constructor
  · intro s
    rcases spc.shape s with h|⟨i,h⟩
    · exact card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (wide sp spc h))
    exact ⟨_,tip_kept spc h⟩
  intro s t ne x hx
  rcases spc.shape t with h|⟨i,h⟩
  · obtain ⟨y,hy,z,hz,diff⟩ := one_lt_card.mp (wide sp spc h)
    by_contra! no
    have xi := keep_fit s hx
    have off (j : U) (hj : j ∈ keep B t) : j ∉ s.val :=
      fun js => ne (same_tile sp js (keep_fit _ hj))
    exact diff (one_exit sp xi (off y hy) (off z hz) (no y hy) (no z hz))
  exact ⟨_,tip_kept spc h,fun e => (mem_filter.mp hx).2 ⟨_,⟨t,h⟩,e⟩⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Corners
