import Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchorContacts

/-!
# Trimming large supports and high ranks around one anchor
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

variable [Fintype I] {o : I}


theorem trim (hv : Recognizes V u) (ho : ∀ i, (column V o).card ≤ (column V i).card)
    (hs : 0 < s) (hm : V.card ≤ s^3) (b : ℕ) :
    ∃ G, Supports V G (contacts V o) (excess V (column V o).card) u b s ∧
      b*(univ \ G).card ≤ (column V o).card*u + b*(s*u) := by
  let T := low univ (column V) (s^2)
  let G := T.filter fun i => (contacts V o i).card ≤ b
  have ht : (univ \ T).card ≤ s*u := heavy_bound hv univ hs hm
  have hh : b*(T \ G).card ≤ (column V o).card*u := by
    have hl (i) (hi : i ∈ T \ G) : b ≤ (contacts V o i).card-1 := by
      obtain ⟨hi,hh⟩ := mem_sdiff.mp hi
      have hh' : ¬ (contacts V o i).card ≤ b := fun he => hh (mem_filter.mpr ⟨hi,he⟩)
      omega
    have hc := (sum_le_sum hl).trans (sum_le_sum_of_subset (subset_univ _))
    rw [sum_const,smul_eq_mul,mul_comm] at hc
    exact hc.trans ((Nat.le_add_right ..).trans (contact_moment hv o))
  refine ⟨G,⟨fun i _ => contact_nonempty hv o i,fun _ hi => (mem_filter.mp hi).2,
    ?_,?_,?_⟩,?_⟩
  · intro j
    convert contact_degree hv G o j using 1
    congr 2
  · intro i hi
    have hc : (column V i).card ≤ s^2 := (mem_filter.mp (mem_filter.mp hi).1).2
    have := hv.positive o
    have := ho i
    unfold excess
    omega
  · intro i _ j _ hd
    refine ⟨fun x hx => mem_inter.mpr ⟨(mem_inter.mp hx).1, hd.2 (mem_inter.mp hx).2⟩,?_⟩
    have := hv.rank_lt hd
    have := ho i
    unfold excess
    omega
  have he : (univ \ G).card = (univ \ T).card + (T \ G).card := by
    have := card_sdiff_add_card_eq_card (subset_univ G)
    have := card_sdiff_add_card_eq_card (subset_univ T)
    have := card_sdiff_add_card_eq_card (show G ⊆ T from filter_subset ..)
    omega
  rw [he,mul_add,add_comm]
  exact Nat.add_le_add hh (Nat.mul_le_mul_left b ht)

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
