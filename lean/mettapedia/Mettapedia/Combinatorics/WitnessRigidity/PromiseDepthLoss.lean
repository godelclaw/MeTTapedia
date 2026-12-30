import Mettapedia.Combinatorics.WitnessRigidity.PromiseDepthSlope

/-!
# One slack variable for the pin counts and the sharing penalty
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
open Finset CrossRead CrossMass Concentration Real
open scoped Classical

noncomputable section

open Filter Topology

variable {d u : ℕ → ℝ} {a z x y g : ℝ} {n : ℕ}

def slack (d : ℕ → ℝ) (n : ℕ) := d n / log n

def dilation (n : ℕ) : ℝ := 1 + 8/log n

def loss (r : ℝ) := log (4 / r^2)

theorem log_nat : Tendsto (fun n : ℕ => log n) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem dilation_one : Tendsto dilation atTop (𝓝 1) := by
  unfold dilation
  simpa only [add_zero] using ((tendsto_const_nhds (x := (1:ℝ))).add
    ((tendsto_const_nhds (x := (8:ℝ))).div_atTop log_nat))

theorem slack_pos (hp : ∀ᶠ n in atTop, 0 < d n) :
    ∀ᶠ n in atTop, 0 < slack d n := by
  filter_upwards [hp,log_nat.eventually_gt_atTop 0] with n hn hl
  exact div_pos hn hl

theorem loss_ratio (hp : ∀ᶠ n in atTop, 0 < d n)
    (ha : Tendsto (fun n => log (1/d n) / log n) atTop (𝓝 a)) :
    Tendsto (fun n => loss (slack d n) / log n) atTop (𝓝 (2*a)) := by
  have hc : Tendsto (fun n : ℕ => log 4 / log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop log_nat
  have ht := (log_cost 1).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl := hc.add ((tendsto_const_nhds (x := (2:ℝ))).mul (ha.add ht))
  rw [add_zero,zero_add] at hl
  apply hl.congr'
  filter_upwards [hp,log_nat.eventually_gt_atTop 0] with n hn hlog
  change 0 < log n at hlog
  change log 4/log n + 2*(log (1/d n)/log n + log (1*log n)/log n) = _
  unfold loss slack
  rw [log_div one_ne_zero hn.ne',log_one,one_mul,
    log_div (by norm_num : (4:ℝ) ≠ 0) (by positivity),log_pow,
    log_div hn.ne' hlog.ne']
  ring

theorem enough_slack (hp : ∀ᶠ n in atTop, 0 < d n)
    (ha : Tendsto (fun n => log (1/d n) / log n) atTop (𝓝 a)) (hz : 2*a < 1) :
    ∀ᶠ n in atTop, 4 ≤ (slack d n)^2*n := by
  filter_upwards [slack_pos hp,log_nat.eventually_gt_atTop 0,
    (loss_ratio hp ha).eventually (gt_mem_nhds hz),
    eventually_gt_atTop 0] with n hr hl hv hn
  have h := (div_lt_iff₀ (show 0 < log n from hl)).mp hv
  rw [one_mul,loss] at h
  have hh := (Real.log_le_log_iff (by positivity) (by positivity)).mp h.le
  rw [mul_comm]
  exact (div_le_iff₀ (by positivity)).mp hh

end

end Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
