import Mettapedia.Combinatorics.WitnessRigidity.ArrayScaleForecast

/-!
# Pair counts control the optimum at zero intensity even for oscillating caps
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

theorem sparse (hl : Tendsto (fun i => intensity (N i) (W i)) atTop (𝓝 0)) :
    Tendsto (fun i => optimum (N i) (W i) - factor (W i)) atTop (𝓝 0) := by
  have hp := pair_limit hx hf
  have ht := (tendsto_const_nhds (x := (1:ℝ))).div_atTop hx
  have hh := ((tendsto_const_nhds (x := (1:ℝ))).add
    ((tendsto_const_nhds (x := (2:ℝ))).div_atTop hx)).mul (hl.add ht)
  have he := (hp.add hh).add (ht.pow 2)
  simp only [add_zero,mul_zero,zero_pow (by decide : 2 ≠ 0)] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hp he ?_ ?_
  · filter_upwards [hf] with i hi
    exact sub_le_sub_right (pair_le hi.1 hi.2) _
  filter_upwards [hf,hx.eventually_gt_atTop 1] with i hi hx'
  linarith [split hi.1 hi.2 hx']

theorem sparse_relative (hl : Tendsto (fun i => intensity (N i) (W i)) atTop (𝓝 0)) :
    Tendsto (fun i => optimum (N i) (W i) / forecast (N i) (W i)) atTop (𝓝 1) := by
  have hs := sparse hx hf hl
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have ht := half_pos he
  filter_upwards [hf,hx.eventually_gt_atTop 1,hs.eventually (Ioo_mem_nhds
    (neg_lt_zero.mpr ht) ht),hl.eventually (gt_mem_nhds ht)] with i hi hq hg ha
  have hv := forecast_ge (n := N i) hi.2
  have hv' : 0 < forecast (N i) (W i) := by linarith
  have hu : forecast (N i) (W i) ≤ factor (W i)+intensity (N i) (W i) :=
    joint_upper (zero_le_one.trans (one_le_factor hi.2)) (intensity_ge hi.1 hq)
  have hd : factor (W i) ≤ forecast (N i) (W i) := joint_first ..
  obtain ⟨hl',hu'⟩ := hg
  rw [Real.dist_eq,abs_lt,lt_sub_iff_add_lt,sub_lt_iff_lt_add,
    lt_div_iff₀ hv',div_lt_iff₀ hv']
  have hh := mul_le_mul_of_nonneg_left hv he.le
  constructor <;> linarith

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayScale
