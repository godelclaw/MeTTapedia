import Mettapedia.Combinatorics.WitnessRigidity.SpokeFitExact
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The independent repetition rate of the Petersen spoke support

The finite equal-sum estimate traps feasibility between the full power
and that power divided by a linear factor. The rate theorem also applies
to any sequence obeying these bounds, without an existence hypothesis
for its limit.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SpokeFit
open Priced Finset Filter Topology

noncomputable def root (a : ℕ → ℕ) (d : ℕ) : ℝ := (a d : ℝ) ^ (d : ℝ)⁻¹

theorem linear_loss {k b : ℕ} (a : ℕ → ℕ) (pos : 0 < b)
    (bounds : ∀ d, a d ≤ b^d ∧ b^d ≤ (d*k+1)*a d) :
    Tendsto (root a) atTop (𝓝 (b : ℝ)) := by
  have hb : (0 : ℝ) < b := by exact_mod_cast pos
  refine tendsto_order.2 ⟨fun x hx => ?_, fun y hy => ?_⟩
  · rcases lt_or_ge x 0 with neg | nn
    · exact Eventually.of_forall fun _ => neg.trans_le (Real.rpow_nonneg (by positivity) _)
    have r0 : 0 ≤ x / b := div_nonneg nn hb.le
    have r1 : x / b < 1 := (div_lt_one hb).mpr hx
    have lim : Tendsto (fun d : ℕ => ((d : ℝ)*k+1)*(x / b)^d) atTop (𝓝 0) := by
      have h := ((tendsto_self_mul_const_pow_of_lt_one r0 r1).const_mul (k : ℝ)).add
        (tendsto_pow_atTop_nhds_zero_of_lt_one r0 r1)
      simpa only [add_mul, one_mul, mul_left_comm (k : ℝ), mul_assoc,
        mul_zero, add_zero] using h
    filter_upwards [lim.eventually (gt_mem_nhds zero_lt_one), eventually_gt_atTop 0]
      with d h hd
    have low : (b : ℝ)^d ≤ ((d : ℝ)*k+1)*a d := by exact_mod_cast (bounds d).2
    have lt : x^d < a d := by
      rw [div_pow, ← mul_div_assoc, div_lt_one (pow_pos hb _)] at h
      exact lt_of_mul_lt_mul_left (h.trans_le low) (by positivity)
    have h' := Real.rpow_lt_rpow (pow_nonneg nn d) lt
      (show 0 < (d : ℝ)⁻¹ by positivity)
    rwa [Real.pow_rpow_inv_natCast nn hd.ne'] at h'
  · filter_upwards [eventually_gt_atTop 0] with d hd
    have up : (a d : ℝ) ≤ (b : ℝ)^d := by exact_mod_cast (bounds d).1
    have h := Real.rpow_le_rpow (by positivity) up (show 0 ≤ (d : ℝ)⁻¹ by positivity)
    rw [Real.pow_rpow_inv_natCast hb.le hd.ne'] at h
    exact h.trans_lt hy

theorem capacity :
    Tendsto (root fun d => freeWidth (spoke d) univ) atTop (𝓝 21) := by
  simpa using linear_loss (k := 4) (b := 21) _ (by decide) repeated_free

end Mettapedia.Combinatorics.WitnessRigidity.SpokeFit
