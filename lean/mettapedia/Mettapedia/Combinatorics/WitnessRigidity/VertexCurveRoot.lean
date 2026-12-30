import Mettapedia.Combinatorics.WitnessRigidity.VertexCurveWallis

/-!
# Upper and lower square root bounds with the same leading coefficient
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
open Finset Trigger Trigger.Filters
open scoped Classical

noncomputable section

open scoped Real
variable {I : Type} {S T E : Finset I} {i j : I} {F G : Finset (Finset I)} {R Y B D P : Finset I} {k n : ℕ}


def leading := Real.sqrt (π/8)
def allowance (n : ℕ) := leading * Real.sqrt ((n:ℝ)+4)

theorem leading_pos : 0 < leading := by unfold leading; positivity

theorem square_bounds (k : ℕ) :
    π/8 * (2*(k:ℝ)+2) ≤ radius (2*k)^2 ∧
      radius (2*k)^2 ≤ π/8 * (2*(k:ℝ)+4) := by
  rw [radius_square]
  have hl := Real.Wallis.le_W k
  have hh := Real.Wallis.W_le k
  constructor
  · have hh' := mul_le_mul_of_nonneg_right hl (sq_nonneg ((k:ℝ)+1))
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) hh'
    field_simp
    ring
  rw [div_le_iff₀ (by positivity)]
  have he := mul_le_mul_of_nonneg_right hh (sq_nonneg ((k:ℝ)+1))
  linarith only [he,mul_nonneg Real.pi_pos.le (Nat.cast_nonneg (α := ℝ) k)]

theorem square_bounds_all (n : ℕ) :
    π/8 * (n:ℝ) ≤ radius n ^ 2 ∧ radius n ^ 2 ≤ π/8 * ((n:ℝ)+4) := by
  rcases Nat.even_or_odd n with ⟨k,hk⟩|⟨k,hk⟩
  · rw [show n = 2*k by omega]
    push_cast
    obtain ⟨ha,hb⟩ := square_bounds k
    exact ⟨by linarith only [ha,Real.pi_pos],hb⟩
  rw [hk,consecutive]
  push_cast
  obtain ⟨ha,hb⟩ := square_bounds k
  constructor <;> linarith only [ha,hb,Real.pi_pos]

theorem radius_lower (n : ℕ) : leading * Real.sqrt n ≤ radius n := by
  have h := Real.sqrt_le_sqrt (square_bounds_all n).1
  rwa [Real.sqrt_sq (radius_pos n).le,Real.sqrt_mul (by positivity : 0 ≤ π/8)] at h

theorem radius_upper (h : k ≤ n) : radius k ≤ allowance n := by
  have hh := (square_bounds_all k).2.trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (show (k : ℝ) ≤ n by exact_mod_cast h) 4) (by positivity))
  have he := Real.sqrt_le_sqrt hh
  rwa [Real.sqrt_sq (radius_pos _).le,Real.sqrt_mul (by positivity : 0 ≤ π/8)] at he

end

end Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
