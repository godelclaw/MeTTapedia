import Mettapedia.Combinatorics.WitnessRigidity.ArrayCapCost

/-!
# Every smaller multiple of the square root is affordable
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


def width (k : ℕ) := √((k:ℝ)*(k-1:ℝ))

theorem width_pos (hk : 2 ≤ k) : 0 < width k := by
  have hh : (2:ℝ) ≤ k := by exact_mod_cast hk
  unfold width
  exact sqrt_pos.mpr (mul_pos (by linarith) (by linarith))

theorem width_sq (hk : 2 ≤ k) : width k ^ 2 = (k:ℝ)*(k-1:ℝ) := by
  have hh : (2:ℝ) ≤ k := by exact_mod_cast hk
  exact sq_sqrt (mul_nonneg (by linarith) (by linarith))

theorem cheaper (hk : 2 ≤ k) (hc : 0 < c) (hw : c < width k) :
    factor k/(k:ℝ)^2*c^2 < 1 := by
  have hh : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0:ℝ) < k := by linarith
  have ht : 0 < (k:ℝ)-1 := by linarith
  have he : c^2 < (k:ℝ)*(k-1:ℝ) := by rw [← width_sq hk]; gcongr
  unfold factor
  field_simp
  nlinarith

def trial (c : ℝ) (m : ℕ) := ⌊c*√(m:ℝ)⌋₊

theorem root_top : Tendsto (fun m : ℕ => √(m:ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

theorem trial_top (hc : 0 < c) : Tendsto (trial c) atTop atTop :=
  tendsto_nat_floor_atTop.comp (root_top.const_mul_atTop hc)

theorem trial_rate (hc : 0 < c) :
    Tendsto (fun m : ℕ => (trial c m:ℝ)/√(m:ℝ)) atTop (𝓝 c) :=
  (tendsto_nat_floor_mul_div_atTop hc.le).comp root_top

theorem trial_le (hk : 2 ≤ k) (hc : 0 < c) (hw : c < width k) :
    ∀ᶠ m : ℕ in atTop, trial c m ≤ largest m k := by
  have ht := trial_top hc
  have hu := ((spend_rate hk).comp ht).mul ((trial_rate hc).pow 2)
  filter_upwards [ht.eventually_ge_atTop 2,eventually_gt_atTop (0:ℕ),
    hu.eventually (gt_mem_nhds (cheaper hk hc hw))] with m hn hm hh
  have hp : 0 < (trial c m:ℝ) := by exact_mod_cast (show 0 < trial c m by omega)
  have he : (0:ℝ) < m := by exact_mod_cast hm
  simp only [Function.comp_apply,div_pow,sq_sqrt he.le] at hh
  have hs : (spend (trial c m) k:ℝ) < (m:ℝ) := by
    field_simp at hh
    exact hh
  obtain ⟨I,_,V,hI,hv,hb⟩ := affordable hk hn
  rw [← hI]
  exact width_le hv (hb.trans (by exact_mod_cast hs.le))

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCap
