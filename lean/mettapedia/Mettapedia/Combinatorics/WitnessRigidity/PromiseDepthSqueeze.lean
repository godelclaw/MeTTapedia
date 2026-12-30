import Mettapedia.Combinatorics.WitnessRigidity.PromiseDepthVary

/-!
# Taking a joint limit in the monotone upper construction
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
open Finset CrossRead CrossMass Concentration Real
open scoped Classical

noncomputable section

open Filter Topology

variable {d u : ℕ → ℝ} {a z x y g : ℝ} {n : ℕ}

def cap (d : ℕ → ℝ) (n : ℕ) :=
  slack d n * ceiling n (leftEnd (d n)) (rightEnd (d n))

theorem cap_limit (hd : Tendsto d atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < d n) :
    Tendsto (cap d) atTop (𝓝 (log 2/4)) := by
  have hh := half_slope hd hp (tendsto_const_nhds (x := (1:ℝ)))
  simp only [one_mul] at hh
  have h₁ := (tendsto_const_nhds (x := (2:ℝ))).mul hd
  have h₂ := (hd.div_atTop log_nat).mul
    ((tendsto_const_nhds (x := log 3+log 2+2*log 4)).add (log_right hd))
  have h₃ := (hh.div_atTop log_nat).mul (tendsto_const_nhds (x := log 32))
  have ht := ((h₁.add hh).add h₂).add h₃
  simp only [mul_zero,zero_mul,zero_add,add_zero] at ht
  apply ht.congr'
  filter_upwards [log_nat.eventually_gt_atTop 0] with n hl
  change 0 < log n at hl
  unfold cap ceiling overhead slack
  field_simp
  ring

theorem norm_le (orTop unnegated : Bool)
    (hd : Tendsto d atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < d n) :
    ∀ᶠ n in atTop, normalized orTop unnegated d n ≤ cap d n := by
  filter_upwards [hp,slack_pos hp,eventually_gt_atTop 0,
    hd.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with n hn hr hn' hv
  have he : 0 < leftEnd (d n) := sub_pos.mpr hv
  have hh : leftEnd (d n)+leftEnd (d n) < 1 := by unfold leftEnd;linarith
  rw [norm_eq,cap,show rightEnd (d n) = 1-leftEnd (d n) by unfold leftEnd rightEnd;ring]
  exact mul_le_mul_of_nonneg_left (upper_size hn' he he hh) hr.le

theorem norm_ge (orTop unnegated : Bool)
    (hd : Tendsto d atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < d n)
    (ha : Tendsto (fun n => log (1/d n) / log n) atTop (𝓝 a)) (hz : 2*a < 1) :
    ∀ᶠ n in atTop, min 1 (scaled d n) ≤ normalized orTop unnegated d n := by
  have ht : Tendsto (slack d) atTop (𝓝 0) := hd.div_atTop log_nat
  have hh := ((tendsto_const_nhds (x := (8:ℝ))).mul ht).add hd
  rw [mul_zero,zero_add] at hh
  filter_upwards [eventually_gt_atTop 0,hp,slack_pos hp,enough_slack hp ha hz,
    hh.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with n hn hg hr hs he
  exact scale_lower orTop unnegated hn hg hr (lt_sub_iff_add_lt.mpr he) hs

end

end Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
