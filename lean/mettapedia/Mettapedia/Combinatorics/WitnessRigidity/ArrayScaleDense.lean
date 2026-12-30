import Mettapedia.Combinatorics.WitnessRigidity.ArrayScaleMiddle

/-!
# The limiting coefficient when information dominates pair coverage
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



theorem upper_dense (hn : 2 ≤ n) (hu : 2 ≤ u) (hx : 1 < ratio n u)
    (ha : 0 < intensity n u) (hp : pairPrice n u ≤ 3) :
    optimum n u / intensity n u ≤ 7/intensity n u + (1+2/ratio n u) := by
  have he := split hn hu hx
  have hh : 1/ratio n u ≤ 1 := (div_le_one (by linarith)).mpr hx.le
  have h₀ : 0 ≤ 1/ratio n u := div_nonneg zero_le_one (by linarith)
  have hlt : 2/ratio n u = 2*(1/ratio n u) := by ring
  rw [div_le_iff₀ ha,add_mul,div_mul_cancel₀ _ ha.ne']
  rw [hlt] at he ⊢
  nlinarith [sq_nonneg (1/ratio n u)]

include hx hf

theorem dense (hl : Tendsto (fun i => intensity (N i) (W i)) atTop atTop) :
    Tendsto (fun i => optimum (N i) (W i) / intensity (N i) (W i)) atTop (𝓝 1) := by
  have hq := (tendsto_const_nhds (x := (2:ℝ))).div_atTop hx
  have ht := (tendsto_const_nhds (x := (1:ℝ))).div_atTop (Real.tendsto_log_atTop.comp hx)
  have he := (tendsto_const_nhds (x := (1:ℝ))).div (ht.const_add 1) (by norm_num)
  have hu := ((tendsto_const_nhds (x := (7:ℝ))).div_atTop hl).add (hq.const_add 1)
  rw [add_zero,div_one] at he
  rw [add_zero,zero_add] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' he hu ?_ ?_
  · filter_upwards [hf,hx.eventually_gt_atTop 1,hl.eventually_gt_atTop 0]
      with i hi hq' ha
    have := Real.log_pos hq'
    dsimp only [Function.comp_def,Pi.div_apply]
    rw [div_le_div_iff₀ (by positivity) ha,one_mul]
    exact entropy hi.1 hi.2 hq'
  obtain ⟨B,hB⟩ := pair_upper zero_lt_one
  filter_upwards [hf,hx.eventually_gt_atTop 1,hx.eventually_gt_atTop B,
    hl.eventually_gt_atTop 0] with i hi hq' hb ha
  exact upper_dense hi.1 hi.2 hq' ha (by linarith [hB _ _ hi.2 hb,factor_two hi.2])

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayScale
