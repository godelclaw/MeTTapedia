import Mettapedia.Combinatorics.WitnessRigidity.SkipMaskProfile

/-!
# The overlap penalty costs at most 960 clean-edge units
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipMask
open Finset CrossMass CrossRead SkipLaw SkipTrace SkipEdge
open scoped Classical

variable {I B : Type*}

noncomputable section

theorem ratio_growth : growth ≤ ratio := by norm_num [growth,ratio]
theorem ratio_ge : 1 ≤ ratio := growth_ge.trans ratio_growth
theorem ratio_pos : 0 < ratio := zero_lt_one.trans_le ratio_ge

theorem pay_one : 16 / 15 ≤ ratio ^ 20 := by
  refine le_trans ?_ (one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1/300) 20)
  norm_num

theorem pay_cost (r : ℕ) : ((16/15:ℝ)^r)^48 ≤ ratio^(960 * r) := by
  rw [← pow_mul,Nat.mul_comm,show 960 = 20 * 48 by decide,Nat.mul_assoc,pow_mul ratio 20]
  exact pow_le_pow_left₀ (by norm_num) pay_one _

theorem pay_mask {h r e ℓ : ℕ} (hs : 16 * (2 * e) + (960 * r + ℓ) ≤ 16 * h) :
    (ratio^(2*e))^16 * (((16/15:ℝ)^r)^48 * growth^ℓ) ≤ (ratio^h)^16 := by
  rw [← pow_mul ratio,← pow_mul ratio,Nat.mul_comm (2*e),Nat.mul_comm h]
  refine le_trans ?_ (pow_le_pow_right₀ ratio_ge hs)
  rw [pow_add,pow_add]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (pay_cost r)
    (pow_le_pow_left₀ growth_pos.le ratio_growth _) (pow_nonneg growth_pos.le _)
    (pow_nonneg ratio_pos.le _)) (pow_nonneg ratio_pos.le _)

theorem direct_gain {h r e ℓ : ℕ} {δ : ℝ} (hd : 0 ≤ δ)
    (hb : δ ^ 3 * ratio^h ≤ ratio^(2 * e))
    (hs : 16 * (2 * e) + (960 * r + ℓ) ≤ 16 * h) :
    δ^48 * (((16/15:ℝ)^r)^48 * growth^ℓ) ≤ 1 := by
  have hp := ratio_pos
  have hg := growth_pos
  apply le_of_mul_le_mul_left _ (show 0 < (ratio ^ h)^16 by positivity)
  rw [mul_one,← mul_assoc,mul_comm _ (δ^48),show (48:ℕ) = 3 * 16 by decide,pow_mul δ,← mul_pow]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb 16)
    (by positivity)).trans (pay_mask hs)

theorem absorb {h r e ℓ : ℕ} {D δ μ : ℝ} (hD : 0 ≤ D) (hm : 0 ≤ μ) (hd : 0 ≤ δ)
    (hb : δ ^ 3 * ratio^h ≤ ratio^(2 * e))
    (hs : 16 * (2 * e) + (960 * r + ℓ) ≤ 16 * h)
    (hc : μ ≤ D * (16 / 15)^r * δ) :
    μ ^ 48 * growth ^ ℓ ≤ D ^ 48 := by
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm hc 48)
    (pow_nonneg growth_pos.le _)).trans ?_
  rw [mul_pow,mul_pow,mul_assoc (D ^ 48),mul_comm _ (δ^48),mul_assoc,mul_assoc]
  exact mul_le_of_le_one_right (pow_nonneg hD _) (direct_gain hd hb hs)

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipMask
