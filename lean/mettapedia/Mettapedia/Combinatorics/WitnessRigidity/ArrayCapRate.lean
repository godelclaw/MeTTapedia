import Mettapedia.Combinatorics.WitnessRigidity.ArrayCapTrial

/-!
# Sharp asymptotic width for distinct columns at every fixed cap
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCap
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade ArrayBand

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

open Real Filter Topology
open ArrayScale (factor pairPrice)
variable {x y z a c C X α β ε δ : ℝ} {M N W : ℕ → ℕ}


theorem width_upper (hk : 2 ≤ k) (m : ℕ) :
    (largest m k:ℝ) ≤ width k * √(m:ℝ) + 1 := by
  have hw := width_pos hk
  by_cases hn : largest m k = 0
  · rw [hn,Nat.cast_zero]
    positivity
  have he := Nat.cast_le (α := ℝ) |>.mpr (largest_bound m k)
  push_cast [Nat.cast_sub (show 1 ≤ largest m k by omega),Nat.cast_sub (show 1 ≤ k by omega)] at he
  have hh : (1:ℝ) ≤ largest m k := by exact_mod_cast (show 1 ≤ largest m k by omega)
  have hc : (width k * √(m:ℝ))^2 = (m:ℝ)*((k:ℝ)*(k-1:ℝ)) := by
    rw [mul_pow,width_sq hk,sq_sqrt (by positivity),mul_comm]
  nlinarith [show 0 ≤ width k * √(m:ℝ) by positivity]

theorem width_rate (hk : 2 ≤ k) :
    Tendsto (fun m : ℕ => (largest m k:ℝ)/√(m:ℝ)) atTop (𝓝 (width k)) := by
  rw [tendsto_order]
  constructor
  · intro x hx
    obtain ⟨c,hc,hw⟩ := exists_between (max_lt hx (width_pos hk))
    obtain ⟨hx',hc'⟩ := max_lt_iff.mp hc
    filter_upwards [trial_le hk hc' hw,(trial_rate hc').eventually (lt_mem_nhds hx')]
      with m hm hh
    exact lt_of_lt_of_le hh (div_le_div_of_nonneg_right (by exact_mod_cast hm) (sqrt_nonneg _))
  intro x hx
  have he : Tendsto (fun m : ℕ => width k + 1/√(m:ℝ)) atTop (𝓝 (width k)) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).div_atTop root_top |>.const_add (width k)
  filter_upwards [eventually_gt_atTop (0:ℕ),he.eventually (gt_mem_nhds hx)] with m hm hh
  have hp : 0 < √(m:ℝ) := by positivity
  apply lt_of_le_of_lt _ hh
  rw [div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
  exact width_upper hk m

theorem width_top (hk : 2 ≤ k) :
    Tendsto (fun m : ℕ => largest m k) atTop atTop := by
  obtain ⟨c,hc,hw⟩ := exists_between (width_pos hk)
  exact tendsto_atTop_mono' _ (trial_le hk hc hw) (trial_top hc)

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCap
