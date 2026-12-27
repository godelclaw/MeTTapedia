import MettapediaFourColor.LocalPortSpreadFill

/-!
# A colouring law for two partitions into sets of size at most three
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Sheets
attribute [local instance] Classical.propDecidable


variable {U : Type} [Fintype U] [DecidableEq U]
  {c : F2 → U → Finset U}

structure Grid (c : F2 → U → Finset U) : Prop where
  center : ∀ i x, x ∈ c i x
  flat : ∀ i x y, y ∈ c i x → c i y = c i x
  small : ∀ i x, (c i x).card ≤ 3
  unique : ∀ x y, y ∈ c 0 x → y ∈ c 1 x → x = y

def uses (c : F2 → U → Finset U) (x y : Finset U) : Prop :=
  ∃ u, c 0 u = x ∧ c 1 u = y

theorem Grid.size (b : Grid c) (i j : F2) (T : Finset U) :
    (Finset.univ.filter fun B => ∃ x, c i x = T ∧ c j x = B).card ≤ 3 := by
  by_cases h : ∃ x, c i x = T
  · obtain ⟨x,rfl⟩ := h
    have sub : (Finset.univ.filter fun B => ∃ u, c i u = c i x ∧ c j u = B)
        ⊆ (c i x).image (c j) := by
      intro A a
      obtain ⟨u,h,rfl⟩ := (Finset.mem_filter.mp a).2
      exact Finset.mem_image.mpr ⟨u,h ▸ b.center i u,rfl⟩
    exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (b.small i x))
  simp [show ∀ x, c i x ≠ T from not_exists.mp h]

theorem Grid.fit (b : Grid c) : ∃ f, Palette (uses c) 3 f := by
  apply paint
  · intro x
    have e : row (uses c) x =
        Finset.univ.filter fun y => ∃ u, c 0 u = x ∧ c 1 u = y := by
      ext
      simp only [row_mem,Finset.mem_filter,Finset.mem_univ,true_and,uses]
    rw [e]
    exact b.size 0 1 x
  intro y
  have e : col (uses c) y =
      Finset.univ.filter fun x => ∃ u, c 1 u = y ∧ c 0 u = x := by
    ext
    simp only [col_mem,Finset.mem_filter,Finset.mem_univ,true_and,uses,and_comm]
  rw [e]
  exact b.size 1 0 y

theorem Grid.fill (b : Grid c) :
    ∃ t : U → Ink, (∀ x, t x ≠ 0) ∧ ∀ i x y, y ∈ c i x → x ≠ y → t x ≠ t y := by
  obtain ⟨f,s⟩ := b.fit
  have u (x) : uses c (c 0 x) (c 1 x) := ⟨x,rfl,rfl⟩
  refine ⟨fun x => dye (f (c 0 x) (c 1 x)),fun _ => bright _,?_⟩
  intro i x y hit ne e
  have a := u x
  have d := u y
  have h := dye_inj (s.range a) (s.range d) e
  rcases (show ∀ i : F2, i = 0 ∨ i = 1 by decide +kernel) i with rfl|rfl
  · rw [b.flat _ _ _ hit] at h d
    exact ne (b.unique _ _ hit ((s.lhs a d h).symm ▸ b.center 1 y))
  rw [b.flat _ _ _ hit] at h d
  exact ne (b.unique _ _ ((s.rhs a d h).symm ▸ b.center 0 y) hit)

end Sheets

end
end FourColor.Augment.Local.Port.Height
