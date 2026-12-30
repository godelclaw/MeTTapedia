import Mettapedia.Combinatorics.WitnessRigidity.ArrayCapRate

/-!
# The finite threshold applies eventually at every fixed cap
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


theorem shifted (hk : 2 ≤ k) (s : ℕ) :
    Tendsto (fun m : ℕ => ((largest m k-s:ℕ):ℝ)/√(m:ℝ)) atTop (𝓝 (width k)) := by
  have hh : Tendsto (fun m : ℕ => (s:ℝ)/√(m:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop root_top
  have he := (width_rate hk).sub hh
  rw [sub_zero] at he
  apply he.congr'
  filter_upwards [(width_top hk).eventually_ge_atTop s] with m hm
  rw [Nat.cast_sub hm,sub_div]

theorem near (hk : 2 ≤ k) (s d : ℕ) :
    ∀ᶠ m : ℕ in atTop, d*(m*(k*(k-1))) ≤ (d+1)*(largest m k-s)^2 := by
  have hw := width_pos hk
  have hh : (d:ℝ)*(width k)^2 < ((d:ℝ)+1)*(width k)^2 := by nlinarith
  have he := ((shifted hk s).pow 2).const_mul ((d:ℝ)+1)
  filter_upwards [he.eventually (lt_mem_nhds hh),eventually_gt_atTop (0:ℕ)] with m h hm
  rw [width_sq hk,div_pow,sq_sqrt (by positivity),← mul_div_assoc,lt_div_iff₀ (by positivity)] at h
  have ht := Nat.cast_le (α := ℝ) (m := d*(m*(k*(k-1)))) (n := (d+1)*(largest m k-s)^2)
  apply ht.mp
  push_cast [Nat.cast_sub (show 1 ≤ k by omega)]
  linarith

theorem ready (hk : 2 ≤ k) : ∀ᶠ m : ℕ in atTop, Ready k m := by
  let l := k*(k+1)
  filter_upwards [(width_top hk).eventually_ge_atTop (4*k*l+gap k),
    near hk (gap k) (2*k*l)] with m hm he
  exact ⟨Nat.le_sub_of_add_le hm,he⟩

theorem eventual_inverse (hk : 2 ≤ k) :
    ∃ M, ∀ m ≥ M, ∀ r, AllFit m (k+1) r ↔ largest m k ≤ r*(k+1) :=
  eventually_atTop.mp ((ready hk).mono fun _ hm => exact_inverse hm hk)

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCap
