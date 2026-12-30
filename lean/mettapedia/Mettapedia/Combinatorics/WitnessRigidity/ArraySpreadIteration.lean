import Mettapedia.Combinatorics.WitnessRigidity.ArraySpreadObservation

/-!
# Iterating the loss estimate down to empty fragments
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArraySpread
open Finset Module
open scoped Classical

noncomputable section

variable {I J K : Type} {S T U V W X Y : Finset J} {i j : I} {x y : J}
variable {d n m t k r a b h l q p u v s : ℕ} {G H A B : Finset I} {Z F : I → Finset J}


variable [NeZero b] {f g : J → Fin b}

variable [Fintype J]

theorem Residual.empty_rank (h : Residual G Z A F U 0) (t q : ℕ) :
    (q * A.card) * Fintype.card (History t b J) ≤
      (q*G.card) * (wins G Z U t b).card + (t*G.card)*Fintype.card (History t b J) := by
  rcases A.eq_empty_or_nonempty with ha|ha
  · simp [ha]
  rw [h.zero_rank ha]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left q (card_le_card h.active))).trans
    (Nat.le_add_right ..)

theorem Residual.iterate (h : Residual G Z A F U k) (hg : Spread G Z r)
    (ht : k < 2^t) (hr : (2*b*q)^2 ≤ r) :
    (q * A.card) * Fintype.card (History t b J) ≤
      (q*G.card) * (wins G Z U t b).card + (t*G.card)*Fintype.card (History t b J) := by
  induction t generalizing A F U k with
  | zero =>
    rw [pow_zero] at ht
    have := Nat.eq_zero_of_le_zero (show k ≤ 0 by omega)
    subst k
    exact h.empty_rank _ _
  | succ t ih =>
    rcases Nat.eq_zero_or_pos k with rfl|hk
    · exact h.empty_rank _ _
    have hl : k/2 < 2^t := by rw [pow_succ] at ht; omega
    have he := sum_le_sum (s := (univ : Finset (J → Fin b))) fun f _ =>
      ih (h.advance (mask f)) hl
    rw [← sum_mul,← mul_sum,sum_add_distrib,← mul_sum,sum_const,card_univ,smul_eq_mul] at he
    have hh := Nat.mul_le_mul_right (Fintype.card (History t b J)) (h.retain hg hk hr)
    rw [wins_succ,history_count]
    linarith

theorem Spread.majority (hg : Spread G Z r) (ha : G.Nonempty)
    (hk : ∀ i ∈ G, (Z i).card < 2^t) (hq : 2*t < q) (hr : (2*b*q)^2 ≤ r) :
    Fintype.card (History t b J) < 2*(wins G Z ∅ t b).card := by
  have hh := (initial (show ∀ i ∈ G, (Z i).card ≤ 2^t-1 from fun i hi => by
    have := hk _ hi
    omega)).iterate hg (show 2^t-1 < 2^t from Nat.sub_lt (by positivity) (by decide)) hr
  have hp := card_pos.mpr ha
  have ht : 0 < Fintype.card (History t b J) := Fintype.card_pos
  have he := Nat.mul_lt_mul_of_pos_right hq (Nat.mul_pos hp ht)
  apply Nat.lt_of_mul_lt_mul_left _ (a := q*G.card)
  linarith

end

end Mettapedia.Combinatorics.WitnessRigidity.ArraySpread
