import Mettapedia.Combinatorics.WitnessRigidity.LabelSpread

/-!
# Core occupancy bound for a two-stage labeling
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

variable {Ω Ξ Y H L : Type*} [Fintype Ω] [Fintype H]
variable {p : Ω → Y → H} {g : Ξ → Y → L} {s h q t : ℕ}

variable [Nonempty H] [Fintype L] [Fintype Ξ] [DecidableEq H]

def cost (h q : ℕ) := 8*h + 4*h*q

theorem spread (hc : Collisions p) (hg : Regular g q) (hq : 0 < q)
    (hh : Fintype.card L ≤ 2^t) (ht : 0 < t) (hn : 2*t ≤ Fintype.card H)
    (S : Finset Y) :
    S.card * (∑ z, tick (lost (splitLabel p g) S z)) ≤
      cost (Fintype.card H) q * Fintype.card (Ω × (H → Ξ)) := by
  by_cases hs : 4 * Fintype.card H * q ≤ S.card
  · have he := sum_le_sum (s := univ) (fun w _ => spread_fallback hg hq p w S hh ht hs)
    rw [← mul_sum,← sum_mul,sum_add_distrib,← mul_sum,sum_const,card_univ,smul_eq_mul] at he
    rw [Fintype.sum_prod_type,Fintype.card_prod]
    exact (he.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right
      (hc.scarce S hn) _))).trans_eq (by unfold cost;ring)
  rw [tick_sum]
  exact Nat.mul_le_mul (le_trans (le_of_not_ge hs) (Nat.le_add_left _ _))
    ((card_filter_le _ _).trans card_univ.le)

omit [Fintype Ω] [Fintype H] [Nonempty H] [Fintype L] [DecidableEq H] in
theorem deletion_from_loss {c : ℕ}
    (h : ∀ S : Finset Y, S.card * (∑ w, tick (lost g S w)) ≤ c * Fintype.card Ξ)
    (S : Finset Y) :
    (∑ w, failures g S w) ≤ (c+1) * Fintype.card Ξ := by
  by_cases he : S = ∅
  · simp [he,failures]
  apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr (nonempty_iff_ne_empty.mpr he))
  unfold failures
  rw [sum_comm,mul_sum]
  have hi (d : Y) (hd : d ∈ S) :
      S.card * (∑ w, tick (lost g (S.erase d) w)) ≤ (c+1)*Fintype.card Ξ := by
    have hh := h (S.erase d)
    have hu : (∑ w, tick (lost g (S.erase d) w)) ≤ Fintype.card Ξ := by
      rw [tick_sum]
      exact (card_filter_le _ _).trans card_univ.le
    have hc : S.card = (S.erase d).card + 1 := by
      rw [card_erase_of_mem hd,Nat.sub_add_cancel (card_pos.mpr ⟨_,hd⟩)]
    rw [hc,add_mul,add_mul,one_mul,one_mul]
    exact Nat.add_le_add hh hu
  exact (sum_le_sum hi).trans_eq (by simp)

theorem split_loss (hc : Collisions p) (hg : Regular g q) (hq : 0 < q)
    (hh : Fintype.card L ≤ 2^t) (ht : 0 < t) (hn : 2*t ≤ Fintype.card H)
    (S : Finset Y) :
    (∑ z, failures (splitLabel p g) S z) ≤
      (cost (Fintype.card H) q + 1) * Fintype.card (Ω × (H → Ξ)) :=
  deletion_from_loss (spread hc hg hq hh ht hn) S

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
