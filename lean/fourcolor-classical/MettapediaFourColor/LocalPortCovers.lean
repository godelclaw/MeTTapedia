import MettapediaFourColor.LocalPortForced

/-!
# Five sites using all four colours

At a site whose colour appears just once among the chosen sites,
a Kempe exchange would eliminate that colour unless its component
also reached a site with the partner colour. This holds for every
choice of partner.
-/
namespace FourColor.Augment.Local.Port.Vertex
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {W : Type} {H K : SimpleGraph W} {p q : W → Ink} {a : Ink} {x y : W}

variable {I : Type} {z : I → W}

/-- The chosen sites see all four colours throughout one Kempe class. -/
def Covers (H : SimpleGraph W) (p : W → Ink) (z : I → W) :=
  ∀ q, Route H p q → Function.Surjective (q ∘ z)

theorem Covers.partner (c : Covers H p z) (r : Route H p q) {i : I}
    (alone : ∀ j, q (z j) = q (z i) → j = i) (nz : a ≠ 0) :
    ∃ j, (chains H q a).Reachable (z i) (z j) ∧ q (z j) = q (z i) + a := by
  obtain ⟨j,h⟩ := c (flip H q a (z i)) (r.tail ⟨a,nz,z i,rfl⟩) (q (z i))
  rw [Function.comp_apply,flip] at h
  split at h
  · next e =>
      refine ⟨j,e,?_⟩
      rw [← h,add_assoc,ink_twice,add_zero]
  next e =>
    obtain rfl := alone j h
    exact (e .rfl).elim

theorem Covers.four (c : Covers H p z) (r : Route H p q) {s : Fin 4 → I}
    (all : ∀ i, ∃ j, q (z (s j)) = q (z i)) : Function.Injective (q ∘ z ∘ s) := by
  have onto : Function.Surjective (q ∘ z ∘ s) := by
    intro b
    obtain ⟨i,rfl⟩ := c q r b
    exact all i
  exact (Fintype.bijective_iff_surjective_and_card _).mpr ⟨onto,by decide⟩ |>.1

end
end FourColor.Augment.Local.Port.Vertex
