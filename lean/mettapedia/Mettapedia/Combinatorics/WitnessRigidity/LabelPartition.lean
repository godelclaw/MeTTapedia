import Mettapedia.Combinatorics.WitnessRigidity.LabelThreshold

/-!
# Few small cells in a partition sampled with a pair collision bound
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

variable {Ω Ξ Y H L : Type*} [Fintype Ω] [Fintype H]
variable {p : Ω → Y → H} {g : Ξ → Y → L} {s h q t : ℕ}

def small (p : Ω → Y → H) (S : Finset Y) (w : Ω) :=
  univ.filter fun a => 2 * Fintype.card H * hits p S a w < S.card

theorem thin_charge (s h c : ℕ) :
    s^2 * tick (2*h*c < s) + 8*s*h*c ≤ 4*s^2 + 4*h^2*c^2 := by
  by_cases he : 2*h*c < s
  · rw [tick_true he]
    zify at he ⊢
    nlinarith only [mul_nonneg (show (0:ℤ) ≤ s-2*h*c by linarith)
      (show (0:ℤ) ≤ 3*s-2*h*c by linarith)]
  rw [tick_false he,mul_zero,zero_add]
  zify
  nlinarith only [sq_nonneg ((s : ℤ)-h*c)]

omit [Fintype Ω] in
theorem thin_point (p : Ω → Y → H) (S : Finset Y) (w : Ω) :
    S.card^2 * (small p S w).card + 4 * Fintype.card H * S.card^2 ≤
      4 * Fintype.card H ^ 2 * squares (fun a => hits p S a w) := by
  have hh := sum_le_sum (s := univ) (fun a _ =>
    thin_charge S.card (Fintype.card H) (hits p S a w))
  rw [sum_add_distrib,← mul_sum,← mul_sum,tick_sum,hit_total,sum_add_distrib,sum_const,
    card_univ,smul_eq_mul,← mul_sum] at hh
  unfold small squares
  nlinarith only [hh]

theorem Collisions.thin [Nonempty H] (hc : Collisions p) (S : Finset Y) :
    S.card * (∑ w, (small p S w).card) ≤
      4 * Fintype.card H ^ 2 * Fintype.card Ω := by
  by_cases hs : S.card = 0
  · simp [hs]
  have he : Fintype.card H = Fintype.card H - 1 + 1 :=
    (Nat.sub_add_cancel Fintype.card_pos).symm
  have hh := sum_le_sum (s := univ) fun w _ => thin_point p S w
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,smul_eq_mul,← mul_sum] at hh
  have hb := hc.bound he S
  rw [← he] at hb
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hs)
  nlinarith only [hh,Nat.mul_le_mul_left (4*Fintype.card H)
    (hb.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (Nat.sub_le (Fintype.card H) 1) _))))]

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
