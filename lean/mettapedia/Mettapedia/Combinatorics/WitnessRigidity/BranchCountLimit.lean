import Mettapedia.Combinatorics.WitnessRigidity.BranchCountAbundance
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Subcritical growth costs an arbitrarily small exponential factor
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BranchCount
open Finset DynamicCover Profile ColourBias TreeBias
open scoped Classical

variable {V : Type*} {m n : ℕ}

open Filter Topology

theorem feasible {a B r : ℝ} (pos : 0 < r) (small : r < 1)
    (low : 0 ≤ a) (room : a * (2/3) < r) :
    ∀ᶠ m in atTop, Feasible a B r m := by
  let c := a * (2/3)/r
  have hc : 0 ≤ c := by unfold c; positivity
  have lt : c < 1 := (div_lt_one pos).mpr room
  have lim : Tendsto (fun m : ℕ => 2 * B^2 * ((m:ℝ)+1) * c^m) atTop (𝓝 0) := by
    have h := ((tendsto_self_mul_const_pow_of_lt_one hc lt).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one hc lt)).const_mul (2*B^2)
    simpa only [add_mul,one_mul,mul_assoc,add_zero,mul_zero] using h
  filter_upwards [lim.eventually (gt_mem_nhds (sub_pos.mpr small))] with m h
  change 2*B^2*((m:ℝ)+1)*(a*(2/3)/r)^m < 1-r at h
  rw [div_pow,← mul_div_assoc,div_lt_iff₀ (by positivity),mul_pow] at h
  unfold Feasible
  rw [pow_succ]
  exact le_of_eq_of_le (by ring) h.le

end Mettapedia.Combinatorics.WitnessRigidity.BranchCount
