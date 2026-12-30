import Mettapedia.Combinatorics.WitnessRigidity.ArraySpreadBudget

/-!
# Keeping enough indices after both truncations
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArraySpread
open Finset Module
open scoped Classical

noncomputable section

variable {I J K : Type} {S T U V W X Y : Finset J} {i j : I} {x y : J}
variable {d n m t k r a b h l q p u v s : ℕ} {G H A B : Finset I} {Z F : I → Finset J}


variable {P Q : Finset I × Finset J} {L : Finset (Finset I × Finset J)}


def retained (n m u d p : ℕ) := n - m*u/d - n/p

def shortBudget (m d t p l : ℕ) := p * (p*rate t)^d * volume m l

def low (G : Finset I) (Z : I → Finset J) (d : ℕ) := G.filter fun i => (Z i).card ≤ d

variable [Fintype J]

theorem total_le (hw : ∀ x, degree G Z x ≤ u) : weight G Z ≤ Fintype.card J*u := by
  rw [weight_eq]
  simpa only [sum_const,card_univ,smul_eq_mul] using sum_le_sum (s := univ) fun x _ => hw x

theorem low_size (hw : ∀ x, degree G Z x ≤ u) (hd : 0 < d) :
    G.card - Fintype.card J*u/d ≤ (low G Z d).card := by
  have he : (G \ low G Z d).card*d ≤ Fintype.card J*u := by
    have hh := sum_le_sum (s := G \ low G Z d) fun i hi => by
      obtain ⟨hg,hn⟩ := mem_sdiff.mp hi
      have hh : ¬ (Z i).card ≤ d := fun h => hn (mem_filter.mpr ⟨hg,h⟩)
      exact show d ≤ (Z i).card from le_of_not_ge hh
    rw [sum_const,smul_eq_mul] at hh
    exact hh.trans ((sum_le_sum_of_subset sdiff_subset).trans (total_le hw))
  have hl := (Nat.le_div_iff_mul_le hd).mpr he
  rw [card_sdiff_of_subset (show low G Z d ⊆ G from filter_subset ..)] at hl
  omega

theorem retained_le (h : Packed (low G Z d) Z r p G.card d L)
    (hw : ∀ x, degree G Z x ≤ u) (hd : 0 < d) (hp : 0 < p) :
    retained G.card (Fintype.card J) u d p ≤ mass L := by
  have hh : (low G Z d).card - mass L ≤ G.card/p := by
    rw [Nat.le_div_iff_mul_le hp,mul_comm, Nat.mul_sub]
    have := h.remainder
    omega
  have := low_size hw hd
  unfold retained
  omega

theorem length_le (h : Packed (low G Z d) Z (p*rate t) p G.card d L)
    (hi : Set.InjOn Z G) (hg : 0 < G.card) (l : ℕ) :
    l * (mass L - shortBudget (Fintype.card J) d t p l) ≤ remaining Z L := by
  have hs : low G Z d ⊆ G := filter_subset ..
  have he := h.weight (hi.mono hs) (card_le_card hs) hg l
  have hh : l*mass L ≤ remaining Z L + l*shortBudget (Fintype.card J) d t p l := by
    unfold shortBudget
    linarith
  rw [Nat.mul_sub]
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.ArraySpread
