import Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgradeRelative

/-!
# The same uniform law for distinct intersecting columns
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgrade
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w : ℕ}


open ArrayScale Filter Topology

theorem weak_uniform : Relative weak := by
  refine relative_of_sequences fun N W hx hf => ?_
  have h := uniform hx hf
  have ht := ((tendsto_const_nhds (x := (8:ℝ))).div_atTop hx).const_add 1
  rw [add_zero] at ht
  have hl := h.div ht one_ne_zero
  rw [div_one] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl h ?_ ?_
  · filter_upwards [hf,hx.eventually_gt_atTop 1] with i hi hq
    have hh := (relative hi.1 hi.2 hq.le).2
    have hp : 0 < ratio (N i) (W i) := by linarith
    have hf' : 0 ≤ forecast (N i) (W i) := zero_le_one.trans (forecast_ge hi.2)
    simp only [Pi.div_apply]
    rw [div_le_iff₀ (by positivity),mul_comm (_ / _) (1+8/ratio _ _),← mul_div_assoc]
    exact div_le_div_of_nonneg_right hh hf'
  filter_upwards [hf,hx.eventually_gt_atTop 1] with i hi hq
  exact div_le_div_of_nonneg_right (relative hi.1 hi.2 hq.le).1
    (zero_le_one.trans (forecast_ge hi.2))

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgrade
