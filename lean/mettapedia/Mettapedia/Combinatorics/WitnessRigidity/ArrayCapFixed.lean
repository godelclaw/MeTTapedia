import Mettapedia.Combinatorics.WitnessRigidity.ArrayCapPrice

/-!
# The limiting extension coefficient at fixed capacity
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


def coefficient (k : ℕ) := width k/((k:ℝ)+1)

theorem price_rate (hk : 2 ≤ k) :
    Tendsto (fun m : ℕ => (price m (k+1):ℝ)/√(m:ℝ)) atTop (𝓝 (coefficient k)) := by
  have hh := (width_rate hk).div_const ((k:ℝ)+1)
  have he : Tendsto (fun m : ℕ => 1/√(m:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop root_top
  have ht := hh.add he
  rw [add_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hh ht
  · filter_upwards [ready hk,eventually_gt_atTop (0:ℕ)] with m h hm
    have hc := (ceil_bounds h hk).1
    have hp : (largest m k:ℝ) ≤ (price m (k+1):ℝ)*(k+1:ℝ) := by exact_mod_cast hc
    have hx : 0 < √(m:ℝ) := by positivity
    field_simp
    simpa only [mul_comm] using hp
  filter_upwards [ready hk,eventually_gt_atTop (0:ℕ)] with m h hm
  have hc := (ceil_bounds h hk).2
  have hp : (price m (k+1):ℝ)*(k+1:ℝ) < (largest m k:ℝ)+(k+1:ℝ) := by exact_mod_cast hc
  have hx : 0 < √(m:ℝ) := by positivity
  field_simp
  linarith

theorem close (hc : c < 1) : ∃ k : ℕ, 2 ≤ k ∧ c < coefficient k := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max 2 (2/(1-c)))
  obtain ⟨hk,hh⟩ := max_lt_iff.mp hk
  have hp : 2 ≤ k := le_of_lt (by exact_mod_cast hk)
  have he : (k:ℝ)-1 ≤ width k := by
    nlinarith [width_sq hp, width_pos hp]
  exact ⟨k,hp,(lt_div_iff₀ (by positivity : 0 < (k:ℝ)+1)).mpr
    (by linarith [(div_lt_iff₀ (by linarith : 0 < 1-c)).mp hh])⟩

theorem lower (hc : c < 1) :
    ∃ k : ℕ, 2 ≤ k ∧ ∀ᶠ m : ℕ in atTop, c < (price m (k+1):ℝ)/√(m:ℝ) := by
  obtain ⟨k,hk,hh⟩ := close hc
  exact ⟨k,hk,(price_rate hk).eventually (lt_mem_nhds hh)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCap
