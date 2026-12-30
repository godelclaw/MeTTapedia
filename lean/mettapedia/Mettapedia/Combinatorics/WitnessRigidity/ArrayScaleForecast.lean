import Mettapedia.Combinatorics.WitnessRigidity.ArrayScaleSandwich

/-!
# One expression for pair coverage and separation costs
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayScale
open Finset
open scoped Classical

noncomputable section

open ArrayDesign ArrayPlane ArrayAssembly ArraySpread Real Filter Topology
open TwoFamilies (arrayMinimum pairMinimum)

variable {b r l n p d s m w u k t v : ℕ}
variable {x y z a c h C X α β ε δ : ℝ} {M N W : ℕ → ℕ}


def joint (z a : ℝ) := (z + √(z^2 + 4*a^2))/2

def forecast (n u : ℕ) := joint (factor u) (intensity n u)

theorem joint_one (a : ℝ) : joint 1 a = curve a := by simp [joint,curve]

theorem joint_first (z a : ℝ) : z ≤ joint z a := by
  have hh := Real.sqrt_le_sqrt (show z^2 ≤ z^2+4*a^2 by nlinarith [sq_nonneg a])
  rw [Real.sqrt_sq_eq_abs] at hh
  unfold joint
  linarith [le_abs_self z]

theorem joint_second (hz : 0 ≤ z) (a : ℝ) : a ≤ joint z a := by
  have hh := Real.sqrt_le_sqrt (show (2*a)^2 ≤ z^2+4*a^2 by nlinarith [sq_nonneg z])
  rw [Real.sqrt_sq_eq_abs] at hh
  unfold joint
  linarith [le_abs_self (2*a)]

theorem joint_upper (hz : 0 ≤ z) (ha : 0 ≤ a) : joint z a ≤ z+a := by
  have hh := Real.sqrt_le_sqrt (show z^2+4*a^2 ≤ (z+2*a)^2 by nlinarith)
  rw [Real.sqrt_sq (by positivity)] at hh
  unfold joint
  linarith

theorem intensity_ge (hn : 2 ≤ n) (hq : 1 < ratio n u) : 0 ≤ intensity n u :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
    (mul_nonneg (by linarith) (Real.log_nonneg hq.le))

theorem forecast_ge (hu : 2 ≤ u) : 1 ≤ forecast n u :=
  (one_le_factor hu).trans (joint_first ..)

theorem sandwich_forecast (hn : 2 ≤ n) (hu : 2 ≤ u) (hq : 1 < ratio n u) :
    intensity n u ≤ forecast n u ∧ forecast n u ≤ 2 + intensity n u :=
  ⟨joint_second (zero_le_one.trans (one_le_factor hu)) _,
    (joint_upper (zero_le_one.trans (one_le_factor hu)) (intensity_ge hn hq)).trans
      (add_le_add_left (factor_two hu) _)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayScale
