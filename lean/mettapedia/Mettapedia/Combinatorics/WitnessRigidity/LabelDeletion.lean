import Mettapedia.Combinatorics.WitnessRigidity.LabelMoments

/-!
# An integer second moment estimate for the exceptional seeds
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

variable {Ω Y L : Type*}

theorem pointwise (m q x : ℕ) :
    m^2 * tick (x = 0) + 2*m*q*x ≤ m^2 + q^2*x^2 := by
  by_cases hx : x = 0
  · simp [hx]
  rw [tick_false hx,mul_zero,zero_add]
  zify
  nlinarith only [sq_nonneg ((m : ℤ) - q*x)]

theorem cancel_square {m t W b : ℕ} (ht : 0 < t)
    (h : (m+t)^2 * b + 2*(m+t)*(m*W) ≤
      W * (m+t)^2 + m*(m+t)*W) :
    (m+t)*b ≤ t*W := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < m+t by omega)
  nlinarith only [h]

variable [Fintype Ω] {g : Ω → Y → L} {t : ℕ}

theorem miss_bound (h : Regular g t) (ht : 0 < t) (S : Finset Y) (a : L) :
    (S.card+t) * (∑ w, tick (hits g S a w = 0)) ≤ t * Fintype.card Ω := by
  have hp := sum_le_sum (s := univ) (fun w _ =>
    pointwise (S.card+t) (t+1) (hits g S a w))
  rw [sum_add_distrib,← mul_sum,← mul_sum,mul_assoc (2*(S.card+t)),h.first,
    sum_add_distrib,sum_const,card_univ,smul_eq_mul,← mul_sum] at hp
  apply cancel_square ht
  exact hp.trans (Nat.add_le_add_left (h.second S a) _)

/-- Count the bad pairs of a seed and a point in S after removing that point.
The bound t per seed in the average is independent of the size of S. -/
theorem deletion_bound (h : Regular g t) (ht : 0 < t) (S : Finset Y) (a : L) :
    (∑ d ∈ S, ∑ w, tick (hits g (S.erase d) a w = 0)) ≤ t * Fintype.card Ω := by
  by_cases he : S = ∅
  · simp [he]
  apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr (nonempty_iff_ne_empty.mpr he))
  rw [mul_sum]
  have hi (d : Y) (hd : d ∈ S) :
      S.card * (∑ w, tick (hits g (S.erase d) a w = 0)) ≤ t * Fintype.card Ω := by
    refine le_trans (Nat.mul_le_mul_right _ ?_) (miss_bound h ht (S.erase d) a)
    rw [card_erase_of_mem hd]
    omega
  apply le_trans (sum_le_sum hi)
  simp


end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
