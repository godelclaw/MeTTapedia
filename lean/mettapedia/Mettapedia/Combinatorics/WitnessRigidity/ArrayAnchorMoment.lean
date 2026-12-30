import Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchorThin

/-!
# A finite repair theorem from two incidence moments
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


theorem Supports.moment [Fintype J] (h : Supports V G Z z u b s)
    (hB : Budget b (b^3) l t w s a u n m g) (hk : k = b^2*w)
    (hu : 0 < u) (hn : 0 < n) (hl : k*u ≤ 2*n)
    (hh : n ≤ k*u) (hg : G.card ≤ n)
    (hm : (∑ i ∈ G, ((Z i).card-1)) + n ≤ d*u)
    (hz : (∑ i ∈ G, z i) + d*n ≤ k^2*u)
    (hr : (b+2)*k*u ≤ b*m) :
    ∃ H ⊆ G, b*(G \ H).card ≤ G.card ∧
      ∃ A, Partial V H u A ∧ A.card ≤ l^(b^3)*t := by
  have hb := hB.positive
  obtain ⟨p,hp⟩ := hB.multiple
  obtain ⟨τ,H,hH,he,hi⟩ := thin (pow_pos hb 3) h.bounded
  have hH' := (card_le_card hH).trans hg
  have hm' : (∑ i ∈ H, ((Z i).card-1)) + n ≤ d*u :=
    (Nat.add_le_add_right (sum_le_sum_of_subset hH) _).trans hm
  have hz' : (∑ i ∈ H, z i) + d*n ≤ k^2*u :=
    (Nat.add_le_add_right (sum_le_sum_of_subset hH) _).trans hz
  have ht := sufficient hb hp hk hu hn hl hh hH' hm' hz' hr
  refine ⟨H,hH,?_,(h.mono hH).repair hi hB hH' ht⟩
  apply le_of_mul_le_mul_left _ (pow_pos hb 2)
  linarith

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
