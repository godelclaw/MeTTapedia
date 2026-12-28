import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Competition between amplification, escape and Wilson entry

The sixth moment gains a positive exponential rate even after the
entry cost of twenty-four plaquettes. This file checks the rate
comparison and its stability under small losses. The probability
estimate on paths and the linearized transport are separate inputs.
-/

set_option autoImplicit false
noncomputable section

open Real Filter Topology

namespace Mettapedia.QuantumTheory.YangMills.CenteredStar

theorem ternary_moment_rates :
    (27:ℝ)^2 / 19197 = 3/79 ∧ (27:ℝ)^3 / 19197 = 81/79 := by norm_num

theorem sixth_surplus :
    (1:ℝ)/30 < -24 + ((99/100)/(11 * log 3 / (3*π^2))) *
        (6 * log 27 - log 19197) := by
  have ha := log_le_sub_one_of_pos (show (0:ℝ) < 79/81 by norm_num)
  rw [show (79:ℝ)/81 = 19197/3^9 by norm_num, log_div (by norm_num) (by norm_num),
    log_pow] at ha
  have hb : (0:ℝ) < log 3 := log_pos (by norm_num)
  have hc : log 27 = 3 * log 3 := by
    rw [show (27:ℝ) = 3^3 by norm_num,log_pow]
    norm_num
  rw [hc, div_div_eq_mul_div, div_mul_eq_mul_div]
  rw [← sub_lt_iff_lt_add', lt_div_iff₀ (by positivity)]
  have he := pi_gt_d4
  have hf : 3.1415^2 < π^2 := by gcongr
  norm_num at ha
  have hg : 9 * log 3 + 2/81 ≤ 6 * (3 * log 3) - log 19197 := by linarith
  have hi := mul_lt_mul_of_pos_left hf (show (0:ℝ) < 9 * log 3 + 2/81 by positivity)
  have hj := mul_le_mul_of_nonneg_right hg (sq_nonneg π)
  linarith [log_three_lt_d9,log_three_gt_d9]


/-- Robust to perturbations in all four rates. The argument permits
a different onset of the moment estimate for each loss. -/
theorem sixth_growth {ι : Type*} {l : Filter ι} {β steps moment : ι → ℝ}
    (hβ : ∀ᶠ i in l, 0 < β i)
    (ht : Tendsto (fun i => steps i / β i) l (𝓝 ((99/100)/(11 * log 3 / (3*π^2)))))
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l,
      exp (-(24+ε) * β i + steps i * (6 * (log 27 - ε) - (log 19197 + ε))) ≤ moment i) :
    ∀ᶠ i in l, exp (β i / 30) < moment i := by
  let f (e t : ℝ) := -(24+e) + t * (6 * (log 27 - e) - (log 19197 + e))
  let t := (99/100)/(11 * log 3 / (3*π^2))
  have h0 : 1/30 < f 0 t := by simpa [f,t] using sixth_surplus
  have hc : Continuous (fun e => f e t) := by unfold f; fun_prop
  obtain ⟨ε,hε,hε'⟩ := (((hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).eventually
    (lt_mem_nhds h0)).and self_mem_nhdsWithin).exists
  have hd : Continuous (f ε) := by unfold f; fun_prop
  filter_upwards [hβ,h ε hε',(hd.continuousAt.tendsto.comp ht).eventually
    (lt_mem_nhds hε)] with i hi hm hs
  refine lt_of_lt_of_le (exp_lt_exp.mpr ?_) hm
  change 1/30 < f ε (steps i / β i) at hs
  unfold f at hs
  rw [div_mul_eq_mul_div,← sub_lt_iff_lt_add',lt_div_iff₀ hi] at hs
  linarith

end Mettapedia.QuantumTheory.YangMills.CenteredStar
