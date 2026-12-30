import Mettapedia.Combinatorics.WitnessRigidity.ArrayScaleUniform

/-!
# Sharp asymptotic pair covering for every cap as the number of groups diverges
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayScale
open Finset
open scoped Classical

noncomputable section

open ArrayDesign ArrayPlane ArrayAssembly ArraySpread Real Filter Topology
open TwoFamilies (arrayMinimum pairMinimum)

variable {b r l n p d s m w u k t v : ℕ}
variable {x y z a c h C X α β ε δ : ℝ} {M N W : ℕ → ℕ}


theorem normalize_pairs (hn : 2 ≤ n) (hu : 2 ≤ u)
    (hh : n*(n-1) ≤ m*(u*(u-1))) :
    factor u - 1/ratio n u ≤ density n m u := by
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hu' : 2 ≤ (u:ℝ) := by exact_mod_cast hu
  have hn'' : 0 < (n:ℝ) := by linarith
  have hu'' : 0 < (u:ℝ) := by linarith
  have hv : 0 < (u:ℝ)-1 := by linarith
  have he : (n:ℝ)*(n-1 : ℝ) ≤ m*((u:ℝ)*(u-1 : ℝ)) := by
    have := Nat.cast_le (α := ℝ) |>.mpr hh
    push_cast [Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_sub (show 1 ≤ u by omega)] at this
    exact this
  unfold factor density ratio
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hu' hn''.le]

theorem pair_lower (hn : 2 ≤ n) (hu : 2 ≤ u) :
    factor u - 1/ratio n u ≤ pairPrice n u := by
  obtain ⟨U,hc,he,hw⟩ := TwoFamilies.pair_min (I := Fin n) (by simpa) hu
  have hh := pair_count hc hw
  rw [Fintype.card_fin,he] at hh
  exact normalize_pairs hn hu hh

theorem pair_limit
    (hx : Tendsto (fun i => ratio (N i) (W i)) atTop atTop)
    (hf : ∀ᶠ i in atTop, 2 ≤ N i ∧ 2 ≤ W i) :
    Tendsto (fun i => pairPrice (N i) (W i) - factor (W i)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨B,hB⟩ := pair_upper he
  have ht : Tendsto (fun i => 1/ratio (N i) (W i)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hx
  filter_upwards [hf,hx.eventually_gt_atTop B,ht.eventually (gt_mem_nhds he)]
    with i hi hb ht'
  obtain ⟨hn,hw⟩ := hi
  rw [Real.dist_eq,sub_zero,abs_lt]
  constructor <;> linarith [pair_lower hn hw,hB _ _ hw hb]

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayScale
