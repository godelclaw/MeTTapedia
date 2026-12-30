import Mettapedia.Combinatorics.WitnessRigidity.ArrayScaleLoad

/-!
# Positive intensity absorbs rounding and translation orbits uniformly
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayScale
open Finset
open scoped Classical

noncomputable section

open ArrayDesign ArrayPlane ArrayAssembly ArraySpread Real Filter Topology
open TwoFamilies (arrayMinimum pairMinimum)

variable {b r l n p d s m w u k t v : ℕ}
variable {x y z a c h C X α β ε δ : ℝ} {M N W : ℕ → ℕ}


theorem cubic (hn : 0 < n) (ha : 0 < α) (hx : 1 < ratio n u)
    (ht : 3/α ≤ ratio n u) (hi : α ≤ intensity n u) :
    (ratio n u)^3 ≤ n := by
  have hp := Real.log_pos hx
  have hh : 0 < ratio n u := by linarith
  rw [intensity,le_div_iff₀ (by positivity)] at hi
  rw [div_le_iff₀ ha] at ht
  apply (Real.log_le_log_iff (by positivity) (by positivity : 0 < (n:ℝ))).mp
  rw [Real.log_pow]
  norm_num
  linarith [mul_le_mul_of_nonneg_right ht hp.le]

theorem room (hp : 0 < p) (hy : 0 ≤ y) (hx : 1 < x)
    (hz : y < X) (hn : x^3 ≤ n)
    (ht : y*p*(1+(a+1)^2)/(X-y) ≤ x)
    (hs : (s:ℝ) ≤ (a+1)*x) :
    y*((n:ℝ)/p+1+(s:ℝ)^2) ≤ X*((n:ℝ)/p) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hh : 1+(s:ℝ)^2 ≤ (1+(a+1)^2)*x^2 := by
    nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg s) hs 2]
  rw [div_le_iff₀ (sub_pos.mpr hz)] at ht
  have hz' : y*p*(1+(s:ℝ)^2) ≤ (X-y)*n := by
    linarith [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ y*p),
      mul_le_mul_of_nonneg_right ht (sq_nonneg x),
      mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr hz.le)]
  field_simp
  linarith

theorem eventual_room (b : ℕ) (hp : 0 < p) (hy : 0 ≤ y)
    (hz : y < X) (ha : 0 < α) :
    ∀ᶠ x in atTop, ∀ n u : ℕ, 0 < n → 0 < u → ratio n u = x →
      α ≤ intensity n u →
      y*(group p n + (side b (X/p) x:ℝ)^2) ≤ (side b (X/p) x:ℝ)*u := by
  have hX := hy.trans_lt hz
  have he := (side_rate b (show 0 < X/p by positivity)).eventually
    (gt_mem_nhds (lt_add_one (X/p)))
  filter_upwards [eventually_gt_atTop 1,eventually_ge_atTop (3/α),
    eventually_ge_atTop (y*p*(1+(X/p+1)^2)/(X-y)),he] with x hx ht hv hs n u hn hu he' hi
  subst x
  exact overhead hp hu hy
    (room hp hy hx hz (cubic hn ha hx ht hi) hv
      ((div_le_iff₀ (by linarith : 0 < ratio n u)).mp (le_of_lt hs))) (side_ge ..)

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayScale
