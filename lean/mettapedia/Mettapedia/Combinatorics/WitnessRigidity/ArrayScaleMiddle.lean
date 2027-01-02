import Mettapedia.Combinatorics.WitnessRigidity.ArrayScaleSparse

/-!
# Uniform normalization on compact intervals of positive intensity
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayScale
open Finset
open scoped Classical

noncomputable section

open ArrayDesign ArrayPlane ArrayAssembly ArraySpread Real Filter Topology
open TwoFamilies (arrayMinimum pairMinimum)

variable {b r l n p d s m w u k t v : ℕ}
variable {x y z a c h C X α β ε δ : ℝ} {M N W : ℕ → ℕ}

variable (hx : Tendsto (fun i => ratio (N i) (W i)) atTop atTop)
    (hf : ∀ᶠ i in atTop, 2 ≤ N i ∧ 2 ≤ W i)



include hx hf

theorem growing_cap (ha : 0 < α)
    (hl : Tendsto (fun i => intensity (N i) (W i)) atTop (𝓝 α)) :
    Tendsto (fun i => (W i:ℝ)-1) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ hx
  filter_upwards [hf,hx.eventually_gt_atTop 2,
    hx.eventually_ge_atTop (3/(α/2)),hl.eventually (lt_mem_nhds (half_lt_self ha))]
    with i hi hq hc hh
  have he := cubic (show 0 < N i by omega) (half_pos ha) (by linarith) hc (le_of_lt hh)
  rw [← ratio_eq (N i) (by omega : 0 < W i)] at he
  have hp : 0 < ratio (N i) (W i) := by linarith
  rw [pow_succ',mul_le_mul_iff_right₀ hp] at he
  nlinarith

theorem factor_limit (ha : 0 < α)
    (hl : Tendsto (fun i => intensity (N i) (W i)) atTop (𝓝 α)) :
    Tendsto (fun i => factor (W i)) atTop (𝓝 1) := by
  have ht := (tendsto_const_nhds (x := (1:ℝ))).div_atTop (growing_cap hx hf ha hl)
  have he := (tendsto_const_nhds (x := (1:ℝ))).add ht
  rw [add_zero] at he
  refine he.congr' ?_
  filter_upwards [hf] with i hi
  have hh : (2:ℝ) ≤ W i := by exact_mod_cast hi.2
  have hn : (W i:ℝ)-1 ≠ 0 := by linarith
  unfold factor
  field_simp
  ring

theorem middle_relative (ha : 0 < α)
    (hl : Tendsto (fun i => intensity (N i) (W i)) atTop (𝓝 α)) :
    Tendsto (fun i => optimum (N i) (W i) / forecast (N i) (W i)) atTop (𝓝 1) := by
  have hc : curve α ≠ 0 := by linarith [curve_ge α]
  have hh : Tendsto (fun i => forecast (N i) (W i)) atTop (𝓝 (curve α)) := by
    rw [← joint_one]
    have he : Continuous (fun x : ℝ × ℝ => joint x.1 x.2) := by unfold joint; fun_prop
    have ht := (he.tendsto (1,α)).comp ((factor_limit hx hf ha hl).prodMk_nhds hl)
    simpa only [Function.comp_def,forecast] using ht
  have he := (crossover ha hx hl hf).div hh hc
  rwa [div_self hc] at he

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayScale
