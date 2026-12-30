import Mettapedia.Combinatorics.WitnessRigidity.ArrayScaleClique

/-!
# Fixed and growing caps in a single normalization
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayScale
open Finset
open scoped Classical

noncomputable section

open ArrayDesign ArrayPlane ArrayAssembly ArraySpread Real Filter Topology
open TwoFamilies (arrayMinimum pairMinimum)

variable {b r l n p d s m w u k t v : ℕ}
variable {x y z a c h C X α β ε δ : ℝ} {M N W : ℕ → ℕ}


def factor (u : ℕ) := (u:ℝ) / (u-1:ℝ)

theorem one_le_factor (hu : 2 ≤ u) : 1 ≤ factor u := by
  have hh : (2:ℝ) ≤ u := by exact_mod_cast hu
  exact (le_div_iff₀ (by linarith : 0 < (u:ℝ)-1)).mpr (by linarith)

theorem factor_two (hu : 2 ≤ u) : factor u ≤ 2 := by
  have hh : (2:ℝ) ≤ u := by exact_mod_cast hu
  exact (div_le_iff₀ (by linarith : 0 < (u:ℝ)-1)).mpr (by linarith)

theorem twice_clique (hb : 2 ≤ b) : (twice b 0:ℝ) = b*((b:ℝ)-1) := by
  rw [twice_eq]
  push_cast [Nat.cast_sub (show 1 ≤ b by omega)]
  ring

theorem fixed (hu : 2 ≤ u) (he : 0 < ε) :
    ∃ B : ℝ, ∀ n : ℕ, B < ratio n u → pairPrice n u < factor u + ε := by
  have hh : (2:ℝ) ≤ u := by exact_mod_cast hu
  have hh' : 0 < (u:ℝ)-1 := by linarith
  have hf := one_le_factor hu
  have ht : (u:ℝ)^2 < (factor u + ε)*twice u 0 := by
    rw [twice_clique hu,add_mul,factor,← mul_assoc, mul_right_comm,
      div_mul_cancel₀ _ hh'.ne']
    nlinarith [mul_pos (by linarith : 0 < (u:ℝ)) (mul_pos he hh')]
  obtain ⟨B,hB⟩ := eventual_pair hu (by linarith : 0 < (u:ℝ)) (by linarith) ht
  exact ⟨B,fun n hx => hB n u hu hx (by simp [Nat.div_self (by omega : 0 < u)])⟩

theorem flexible (he : 0 < ε) :
    ∃ b : ℕ, 2 ≤ b ∧ ((b:ℝ)+1)^2 < (1+ε)*twice b 0 := by
  obtain ⟨b,hb,hb'⟩ := ((eventually_ge_atTop (2:ℕ)).and
    (eventually_linear (4+ε) he)).exists
  have hh : (2:ℝ) ≤ b := by exact_mod_cast hb
  refine ⟨b,hb,?_⟩
  rw [twice_clique hb]
  nlinarith [mul_lt_mul_of_pos_left hb' (by linarith : 0 < (b:ℝ))]

theorem width_ok (hb : 2 ≤ b) (hu : b*b ≤ u) :
    (u:ℝ) ≤ ((b:ℝ)+1)*(u/b:ℕ) := by
  have h : b ≤ u/b := (Nat.le_div_iff_mul_le (by omega)).mpr hu
  have he := Nat.mod_add_div u b
  have hm := Nat.mod_lt u (show 0 < b by omega)
  exact_mod_cast (show u ≤ (b+1)*(u/b) by rw [add_mul,one_mul]; omega)

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayScale
