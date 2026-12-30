import Mathlib.Analysis.Real.Pi.Wallis
import Mettapedia.Combinatorics.WitnessRigidity.VertexCurveConstants

/-!
# Relating the radius to the partial Wallis product
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
open Finset Trigger Trigger.Filters
open scoped Classical

noncomputable section

open scoped Real
variable {I : Type} {S T E : Finset I} {i j : I} {F G : Finset (Finset I)} {R Y B D P : Finset I} {k n : ℕ}


theorem radius_eq (n : ℕ) :
    radius n = 2^n * (((n/2 : ℕ) : ℝ)+1) /
      (((n:ℝ)+1) * (n.choose (n/2):ℝ)) := by
  rw [radius,midpoint,div_div_eq_mul_div]
  congr 1
  ring

theorem middle_choose (k : ℕ) :
    ((2*k+1).choose k : ℝ) * (k+1) = ((2*k).choose k : ℝ) * (2*k+1) := by
  have hh := Nat.choose_mul_succ_eq (2*k) k
  rw [show 2*k+1-k=k+1 by omega] at hh
  exact_mod_cast hh.symm

theorem consecutive (k : ℕ) : radius (2*k+1) = radius (2*k) := by
  rw [radius_eq,radius_eq,show (2*k+1)/2=k by omega,show 2*k/2=k by omega,pow_succ]
  push_cast
  have h₀ : (0 : ℝ) < (2*k).choose k := by exact_mod_cast Nat.choose_pos (by omega)
  have h₁ : (0 : ℝ) < (2*k+1).choose k := by exact_mod_cast Nat.choose_pos (by omega)
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linear_combination -(2:ℝ)^(2*k+1) * ((k:ℝ)+1) * middle_choose k

theorem wallis_mid (k : ℕ) :
    Real.Wallis.W k = ((2:ℝ)^(2*k))^2 / (((2*k).choose k : ℝ)^2*(2*k+1)) := by
  have he := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2*k by omega)
  rw [show 2*k-k=k by omega] at he
  rw [Real.Wallis.W_eq_factorial_ratio,← he,← pow_mul,
    show 2*k*2 = 4*k by omega]
  push_cast
  have hf : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hc : (0 : ℝ) < (2*k).choose k := by exact_mod_cast Nat.choose_pos (by omega)
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

theorem radius_square (k : ℕ) :
    radius (2*k)^2 = Real.Wallis.W k * ((k:ℝ)+1)^2 / (2*k+1) := by
  rw [radius_eq,show 2*k/2=k by omega,wallis_mid]
  push_cast
  have hc : (0 : ℝ) < (2*k).choose k := by exact_mod_cast Nat.choose_pos (by omega)
  field_simp

end

end Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
