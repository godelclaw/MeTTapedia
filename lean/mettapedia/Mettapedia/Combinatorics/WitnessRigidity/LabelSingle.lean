import Mettapedia.Combinatorics.WitnessRigidity.LabelReserve

/-!
# A finite exact-one estimate from the first two moments
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

variable {Ω Y L : Type*}

theorem one_point (x : ℕ) : 2*x ≤ x^2 + tick (x = 1) := by
  by_cases hx : x = 1
  · simp [hx]
  by_cases hp : x = 0
  · simp [hp]
  rw [tick_false hx,add_zero,sq]
  exact Nat.mul_le_mul_right _ (by omega)

theorem one_arithmetic {q s a W : ℕ} (hs : 2*s ≤ q) (hq : q ≤ 4*s) (hp : 0 < q)
    (h : 2*q*(s*W) ≤ s*(s+(q-1))*W + q^2*a) :
    W ≤ 8*a := by
  have he : s*(s+(q-1))*W ≤ s*(s+q)*W := Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.sub_le _ _) _))
  have h₁ := Nat.mul_le_mul_right (s*W) hs
  have h₂ := Nat.mul_le_mul_right (q*W) hq
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hp (n := 2))
  nlinarith only [h,he,h₁,h₂]

/-- At the matching scale, at least one seed in eight gives exactly one hit. -/
theorem one_bound [Fintype Ω] {g : Ω → Y → L} {t : ℕ} (h : Regular g t)
    (S : Finset Y) (a : L) (hs : 2*S.card ≤ t+1) (hq : t+1 ≤ 4*S.card) :
    Fintype.card Ω ≤ 8 * ∑ w, tick (hits g S a w = 1) := by
  have hp := sum_le_sum (s := univ) (fun w _ => one_point (hits g S a w))
  rw [← mul_sum,sum_add_distrib] at hp
  apply one_arithmetic hs hq (by omega)
  calc
    _ = (t+1)^2 * (2 * ∑ w, hits g S a w) := by rw [← h.first]; ring
    _ ≤ _ := by
      have hh := Nat.mul_le_mul_left ((t+1)^2) hp
      rw [mul_add] at hh
      simpa only [Nat.add_sub_cancel] using hh.trans (Nat.add_le_add_right (h.second S a) _)

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
