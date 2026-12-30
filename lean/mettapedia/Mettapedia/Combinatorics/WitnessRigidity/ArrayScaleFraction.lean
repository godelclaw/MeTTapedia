import Mettapedia.Combinatorics.WitnessRigidity.ArrayScalePairs

/-!
# The target fraction of outer roles is the intensity divided by the positive root
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayScale
open Finset
open scoped Classical

noncomputable section

open ArrayDesign ArrayPlane ArrayAssembly ArraySpread Real Filter Topology
open TwoFamilies (arrayMinimum pairMinimum)

variable {b r l n p d s m w u k t v : ℕ}
variable {x y z a c h C X α β ε δ : ℝ} {M N W : ℕ → ℕ}


theorem root_eq (α : ℝ) : (curve α)^2 = curve α + α^2 := by
  unfold curve
  linarith [Real.sq_sqrt (by positivity : 0 ≤ 1+4*α^2)]

theorem fraction (ha : 0 < α) (hc : curve α < C) :
    ∃ y : ℝ, 0 < y ∧ y < 1 ∧ α*(1-y^2) = y ∧ 1 < C*(1-y^2) := by
  have hh := root_eq α
  have hp : 0 < curve α := lt_of_lt_of_le zero_lt_one (curve_ge _)
  have he : 1 - (α/curve α)^2 = 1/curve α := by
    field_simp
    linarith
  refine ⟨α/curve α,by positivity,?_,?_,?_⟩
  · rw [div_lt_one hp]
    nlinarith
  · rw [he,mul_one_div]
  rw [he,mul_one_div,one_lt_div hp]
  exact hc

theorem twice_id (hb : 2 ≤ b) (r : ℕ) :
    (twice b r:ℝ) = ((b:ℝ)+r)^2 - (r:ℝ)^2 - b := by
  rw [twice_eq]
  push_cast [Nat.cast_sub (show 1 ≤ b by omega)]
  ring

theorem rounded_fraction (ha : 0 < α) (hc : 0 < C) (hy : 0 < y) (hy' : y < 1)
    (he : α*(1-y^2) = y) (hb : 2 ≤ b) (hr : y*((b:ℝ)+r) ≤ r)
    (hr' : (r:ℝ) ≤ y*((b:ℝ)+r)+1)
    (hv : 4*C < ((b:ℝ)+r)*(C*(1-y^2)-1)) :
    ((b:ℝ)+r)^2 < C*twice b r ∧ α*twice b r < r*((b:ℝ)+r) := by
  let V := (b:ℝ)+r
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hv' : 1 ≤ V := by unfold V; linarith [(Nat.cast_nonneg (α := ℝ) r)]
  have hp : 0 < V := by linarith
  have hbv : (b:ℝ) ≤ V := le_add_of_nonneg_right (by positivity)
  have hi : y*V ≤ V := mul_le_of_le_one_left hp.le hy'.le
  have hl : (1-y^2)*V^2-4*V ≤ twice b r := by
    rw [twice_id hb]
    change _ ≤ V^2-(r:ℝ)^2-b
    nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg r) hr' 2]
  have hu : (twice b r:ℝ) < (1-y^2)*V^2 := by
    rw [twice_id hb]
    change V^2-(r:ℝ)^2-b < _
    nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ y*V) hr 2]
  constructor
  · change V^2 < _
    change 4*C < V*(C*(1-y^2)-1) at hv
    linarith [mul_lt_mul_of_pos_right hv hp,mul_le_mul_of_nonneg_left hl hc.le]
  change α*_ < r*V
  linarith [mul_lt_mul_of_pos_left hu ha,congrArg (· * V^2) he,
    mul_le_mul_of_nonneg_right hr hp.le]

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayScale
