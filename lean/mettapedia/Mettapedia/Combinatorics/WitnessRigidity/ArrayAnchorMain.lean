import Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchorTrim

/-!
# Repairing all but a small fraction of columns at high density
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


theorem short (hv : Recognizes V u) (hn : 0 < Fintype.card I)
    (hu : 0 < u) (hm : V.card ≤ k^2) (hl : k*u ≤ 2*Fintype.card I) :
    ∃ o, (∀ i, (column V o).card ≤ (column V i).card) ∧ (column V o).card ≤ 2*k := by
  have hc : (univ : Finset I).Nonempty := card_pos.mp (by simpa using hn)
  obtain ⟨o,_,ho⟩ := univ.exists_min_image (fun i => (column V i).card) hc
  have hd := fun i => ho i (mem_univ i)
  have he := excess_moment hv hd hm
  have hk : Fintype.card I ≤ k*u := hv.bound hm
  have hp := pos_of_mul_pos_left (hn.trans_le hk) (Nat.zero_le _)
  refine ⟨o,hd,?_⟩
  apply le_of_mul_le_mul_right _ (Nat.mul_pos hp hu)
  linarith [Nat.mul_le_mul_left (column V o).card hl,Nat.zero_le (∑ i, excess V (column V o).card i)]

theorem anchored (hv : Recognizes V u) (hn : 0 < Fintype.card I)
    (hu : 0 < u) (hm : V.card ≤ k^2) (hl : k*u ≤ 2*Fintype.card I)
    (hc : V.card ≤ s^3) (hk : k = b^2*w) (hs : b*s ≤ k)
    (hB : Budget b (b^3) l t w s a u (Fintype.card I) m g)
    (hr : (b+2)*k*u ≤ b*m) :
    ∃ H, b*(univ \ H).card ≤ 4*k*u ∧
      ∃ A, Partial V H u A ∧ A.card ≤ l^(b^3)*t := by
  obtain ⟨o,ho,hd⟩ := short hv hn hu hm hl
  obtain ⟨G,hG,hg⟩ := trim hv ho hB.base hc b
  have ht := hv.bound hm
  have h₁ : (∑ i ∈ G, ((contacts V o i).card-1)) + Fintype.card I ≤ (column V o).card*u :=
    (Nat.add_le_add_right (sum_le_sum_of_subset (subset_univ G)) _).trans (contact_moment hv o)
  have h₂ : (∑ i ∈ G, excess V (column V o).card i) + (column V o).card*Fintype.card I ≤ k^2*u :=
    (Nat.add_le_add_right (sum_le_sum_of_subset (subset_univ G)) _).trans (excess_moment hv ho hm)
  obtain ⟨H,hH,hh,hA⟩ := hG.moment hB hk hu hn hl ht (card_le_univ G) h₁ h₂ hr
  refine ⟨H,?_,hA⟩
  have he : (univ \ H).card = (univ \ G).card + (G \ H).card := by
    have := card_sdiff_add_card_eq_card (subset_univ G)
    have := card_sdiff_add_card_eq_card (subset_univ H)
    have := card_sdiff_add_card_eq_card hH
    omega
  rw [he,mul_add]
  linarith [Nat.mul_le_mul_right u hd,Nat.mul_le_mul_right u hs,card_le_univ G]

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
