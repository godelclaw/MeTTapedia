import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesIntervals

/-!
# Bounding all circular occurrences by the length of any one
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
open Finset Module
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F : I → ℝ} {w : Fin (b+1) → J → ℝ} {f g : J → ℝ}

namespace Circle

variable [Fintype J] {Z : I → Finset J}

variable [NeZero (Fintype.card J)] {σ : Numbering J}
variable {p q r : I × Fin (Fintype.card J)}


theorem Short.eq_of_mark (h : Short Z) (hr : Occurs σ Z r)
    (hp : Occurs σ Z p) (hq : Occurs σ Z q)
    (hs : (Z p.1).card ≤ (Z q.1).card) (he : mark Z r p = mark Z r q) : p = q := by
  obtain ⟨y,hy,hz⟩ := h.meets p.1 q.1
  obtain ⟨he₁,he₂⟩ := cut_nested (Fin.isLt _) (Fin.isLt _) hs (h.half q.1)
    (h.overlap hr hp) (h.overlap hr hq)
    ⟨_,Fin.isLt _,(hp.coord r.2 y).mp hy,(hq.coord r.2 y).mp hz⟩ he
  have hc := h.anti p.1 q.1 fun x hx =>
    (hq.coord r.2 x).mpr (he₂ _ (Fin.isLt _) ((hp.coord r.2 x).mp hx))
  exact Prod.ext hc (sub_left_inj.mp (Fin.ext (he₁ (by rw [hc]))))

variable [Fintype I]

def occurrences (σ : Numbering J) (Z : I → Finset J) :=
  univ.filter (Occurs σ Z)

theorem Short.occurrences_le (h : Short Z) (hr : Occurs σ Z r) :
    (occurrences σ Z).card ≤ (Z r.1).card := by
  have hi : Set.InjOn (mark Z r) (occurrences σ Z) := by
    intro p hp q hq he
    have hp := (mem_filter.mp hp).2
    have hq := (mem_filter.mp hq).2
    rcases le_total (Z p.1).card (Z q.1).card with hl|hl
    · exact h.eq_of_mark hr hp hq hl he
    exact (h.eq_of_mark hr hq hp hl he.symm).symm
  have hs : (occurrences σ Z).image (mark Z r) ⊆ range (Z r.1).card := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (h.mark_lt hr (mem_filter.mp hp).2)
  simpa only [card_image_of_injOn hi,card_range] using card_le_card hs

theorem Short.reciprocal (h : Short Z) (σ : Numbering J) :
    ∑ p ∈ occurrences σ Z, (1 : ℝ) / (Z p.1).card ≤ 1 := by
  let W := occurrences σ Z
  rcases W.eq_empty_or_nonempty with hw|hw
  · rw [show occurrences σ Z = ∅ from hw,sum_empty]
    norm_num
  have hp : (0 : ℝ) < W.card := by exact_mod_cast card_pos.mpr hw
  calc
    _ ≤ ∑ _p ∈ W, (1 : ℝ) / W.card := by
      apply sum_le_sum
      intro p h₁
      apply one_div_le_one_div_of_le hp
      exact_mod_cast h.occurrences_le (mem_filter.mp h₁).2
    _ = _ := by rw [sum_const,nsmul_eq_mul]; field_simp

end Circle

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
