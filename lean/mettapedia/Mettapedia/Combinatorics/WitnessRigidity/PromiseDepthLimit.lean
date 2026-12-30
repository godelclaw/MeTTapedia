import Mettapedia.Combinatorics.WitnessRigidity.PromiseDepthRate

/-!
# The asymptotic loss from sharing is logarithmic in the fan-in
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
open Finset CrossRead CrossMass Concentration Real
open scoped Classical

noncomputable section

open Filter Topology

variable {x y z a b n m k δ U : ℝ} {w d : ℕ}

theorem log_cost (c : ℝ) :
    Tendsto (fun n : ℝ => log (c*log n) / log n) atTop (𝓝 0) := by
  by_cases hc : c = 0
  · simp [hc]
  have h₁ : Tendsto (fun n : ℝ => log c / log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_atTop
  have h₂ : Tendsto (fun n : ℝ => log (log n) / log n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_log_atTop
  rw [← add_zero (0:ℝ)]
  apply (h₁.add h₂).congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with n hn
  rw [Real.log_mul hc (log_pos hn).ne',add_div]

theorem limit (x y δ c : ℝ) :
    Tendsto (fun n : ℝ => bound n x y δ (c*log n) / log n) atTop (𝓝 (2+slope x y)) := by
  have h : Tendsto (fun n : ℝ => log (1/y)/log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_atTop
  have hh := (((tendsto_const_nhds (x := (2:ℝ))).add
    ((tendsto_const_nhds (x := slope x y)).mul
      ((tendsto_const_nhds (x := (1:ℝ))).sub (log_cost (2*c/δ))))).sub
      (log_cost (8*c/δ^3))).sub h
  simp only [sub_zero,mul_one] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with n hn
  unfold bound
  rw [show 2*(c*log n)/δ = 2*c/δ*log n by ring,
    show 8*(c*log n)/δ^3 = 8*c/δ^3*log n by ring]
  field_simp [(log_pos hn).ne']

theorem perturb (hx : 0 < x) (hxy : x < y) (hy : y < 1)
    (hz : z < 2+slope x y) :
    ∃ δ : ℝ, 0 < δ ∧ 8*δ < x ∧ 8*δ < 1-y ∧ z < 2+slope (x-8*δ) (y+8*δ) := by
  have h : ContinuousAt (fun d => 2+slope (x-8*d) (y+8*d)) 0 := by
    unfold slope
    have hh := (log_pos ((one_lt_div hx).mpr hxy)).ne'
    have hp := hx.trans hxy
    fun_prop (disch := simp [hh,hp.ne',hx.ne'])
  have he : ∀ᶠ d : ℝ in 𝓝 0, z < 2+slope (x-8*d) (y+8*d) :=
    h.eventually (lt_mem_nhds (by simpa using hz))
  have hl : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d ∧ 8*d < x ∧ 8*d < 1-y ∧
      z < 2+slope (x-8*d) (y+8*d) := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < x/8 by linarith)),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < (1-y)/8 by linarith)),
      he.filter_mono nhdsWithin_le_nhds] with d hd hx hy hz
    exact ⟨hd,by linarith,by linarith,hz⟩
  exact hl.exists

end

end Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
