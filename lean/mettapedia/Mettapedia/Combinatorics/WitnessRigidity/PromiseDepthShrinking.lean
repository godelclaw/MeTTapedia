import Mettapedia.Combinatorics.WitnessRigidity.PromiseDepthSqueeze

/-!
# The sharp constant for subpolynomially shrinking half-gaps
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
open Finset CrossRead CrossMass Concentration Real
open scoped Classical

noncomputable section

open Filter Topology

variable {d u : ℕ → ℝ} {a z x y g : ℝ} {n : ℕ}

theorem lower_window (orTop unnegated : Bool)
    (hd : Tendsto d atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < d n)
    (ha : Tendsto (fun n => log (1/d n) / log n) atTop (𝓝 a)) (hz : 2*a < 1)
    (hb : z < log 2/4*(1-2*a)) (hz' : z < 1) :
    ∀ᶠ n in atTop, z < normalized orTop unnegated d n := by
  filter_upwards [norm_ge orTop unnegated hd hp ha hz,
    (scaled_limit hd hp ha).eventually (lt_mem_nhds hb)] with n hn hv
  exact (lt_min hz' hv).trans_le hn

theorem upper_window (orTop unnegated : Bool)
    (hd : Tendsto d atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < d n)
    (hb : log 2/4 < z) :
    ∀ᶠ n in atTop, normalized orTop unnegated d n < z := by
  filter_upwards [norm_le orTop unnegated hd hp,
    (cap_limit hd hp).eventually (gt_mem_nhds hb)] with n hn hv
  exact hn.trans_lt hv

/-- All limits here are simultaneous. The symmetric promise is low at
weight ≤ (1/2-d)n and high at weight ≥ (1/2+d)n. The normalized quantity
is d times the logarithm of minimum gate count, divided by log n. -/
theorem shrinking (orTop unnegated : Bool)
    (hd : Tendsto d atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < d n)
    (ha : Tendsto (fun n => log (1/d n) / log n) atTop (𝓝 0)) :
    Tendsto (normalized orTop unnegated d) atTop (𝓝 (log 2/4)) := by
  apply tendsto_order.2
  refine ⟨?_,fun _ h => upper_window orTop unnegated hd hp h⟩
  intro z hz
  exact lower_window orTop unnegated hd hp ha (by norm_num) (by simpa using hz)
    (by linarith only [hz,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])

/-- No constant independent of n bounds log size times d in this regime. -/
theorem diverges (orTop unnegated : Bool)
    (hd : Tendsto d atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < d n)
    (ha : Tendsto (fun n => log (1/d n) / log n) atTop (𝓝 0)) :
    Tendsto (fun n => d n * log (optimum orTop unnegated
      (leftEnd (d n)) (leftEnd (d n)) n)) atTop atTop := by
  have hh := (shrinking orTop unnegated hd hp ha).pos_mul_atTop
    (by have := log_pos (by norm_num : (1:ℝ) < 2);positivity) log_nat
  apply hh.congr'
  filter_upwards [log_nat.eventually_gt_atTop 0] with n hn
  change 0 < log n at hn
  simp only [normalized,exponent]
  field_simp

end

end Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
