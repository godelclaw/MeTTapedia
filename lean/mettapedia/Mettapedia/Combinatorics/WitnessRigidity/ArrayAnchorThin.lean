import Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchorTypes

/-!
# Discarding few objects to make all remaining supports injective
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade ArrayBand

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable {P : Finset (Finset J)} {τ : J → Fin r} {G : Finset I}
variable {F : Finset J → Mask r l → Fin t → Finset I}
variable {Z : I → Finset J} {X Y : Finset J}

variable {z : I → ℕ} {H : Finset I}


theorem Supports.mono (h : Supports V G Z z u b s) (hh : H ⊆ G) :
    Supports V H Z z u b s where
  nonempty i hi := h.nonempty i (hh hi)
  bounded i hi := h.bounded i (hh hi)
  degree j := (card_le_card (filter_subset_filter _ hh)).trans (h.degree j)
  width i hi := h.width i (hh hi)
  ordered i hi j hj := h.ordered i (hh hi) j (hh hj)

theorem thin [Fintype J] (hr : 0 < r) (hz : ∀ i ∈ G, (Z i).card ≤ b) :
    ∃ (τ : J → Fin r) (H : Finset I), H ⊆ G ∧
      r*(G \ H).card ≤ b^2 * G.card ∧ ∀ X ∈ H.image Z, Set.InjOn τ X := by
  let f := fun τ : J → Fin r => (G.filter fun i => ¬Set.InjOn τ (Z i)).card
  let m := Fintype.card (J → Fin r)
  have he : ∑ τ, r*f τ ≤ m*(b^2*G.card) := by
    have hh (τ : J → Fin r) : f τ = ∑ i ∈ G, if τ ∈ bad r (Z i) then 1 else 0 := by
      simp only [f,card_filter,bad,mem_filter,mem_univ,true_and]
    simp_rw [hh,mul_sum]
    rw [sum_comm]
    have hc (i) (hi : i ∈ G) :
        ∑ τ, r * (if τ ∈ bad r (Z i) then 1 else 0) ≤ b^2*m := by
      rw [← mul_sum,← card_filter]
      simpa only [filter_mem_eq_inter,univ_inter] using bad_count r (hz i hi)
    apply (sum_le_sum hc).trans
    rw [sum_const,smul_eq_mul]
    exact le_of_eq (by ring)
  have : NeZero r := ⟨hr.ne'⟩
  obtain ⟨τ,_,hτ⟩ := univ.exists_min_image f univ_nonempty
  have hh := (sum_le_sum fun y hy => Nat.mul_le_mul_left r (hτ y hy)).trans he
  rw [sum_const,card_univ,smul_eq_mul] at hh
  let H := G.filter fun i => Set.InjOn τ (Z i)
  have hc : (G \ H).card = f τ := by
    unfold f H
    congr 1
    ext i
    by_cases h : i ∈ G <;> simp [h]
  refine ⟨τ,H,filter_subset ..,?_,?_⟩
  · rw [hc]
    exact le_of_mul_le_mul_left hh Fintype.card_pos
  intro X hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact (mem_filter.mp hi).2

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
