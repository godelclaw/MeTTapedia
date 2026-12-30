import Mettapedia.Combinatorics.WitnessRigidity.VertexCurveThreshold

/-!
# Half volumes and the central layer
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
open Finset Trigger Trigger.Filters
open scoped Classical

noncomputable section

open scoped Real
variable {I : Type} {S T E : Finset I} {i j : I} {F G : Finset (Finset I)} {R Y B D P : Finset I} {k n : ℕ}


theorem central_odd (k : ℕ) :
    2 * binomialSum (2*k+1) (k+1) = 2^(2*k+1) := by
  rw [binomialSum,Nat.sum_range_choose_halfway,pow_succ,pow_mul]
  norm_num [mul_comm]

theorem central_even (k : ℕ) :
    2 * binomialSum (2*k) (k+1) = 2^(2*k) + (2*k).choose k := by
  have he := mass_even k
  rw [mass] at he
  have hh : 2 * (binomialSum (2*k) k : ℝ) + (2*k).choose k = 2^(2*k) := by
    linarith only [he]
  have ha : 2 * binomialSum (2*k) k + (2*k).choose k = 2^(2*k) := by exact_mod_cast hh
  unfold binomialSum at *
  rw [sum_range_succ]
  omega

theorem central_volume (n : ℕ) :
    2^n ≤ 2 * binomialSum n (n/2+1) ∧
    2 * binomialSum n (n/2+1) ≤ 2^n + n.choose (n/2) := by
  rcases Nat.even_or_odd n with ⟨k,hk⟩|⟨k,hk⟩
  · rw [show n=2*k by omega,show 2*k/2=k by omega,central_even]
    omega
  rw [hk,show (2*k+1)/2=k by omega,central_odd]
  exact ⟨le_rfl,Nat.le_add_right _ _⟩

theorem central_le (n : ℕ) : n ≤ n.choose (n/2) := by
  simpa only [Nat.choose_one_right] using Nat.choose_le_middle 1 n

theorem central_even_scale (k : ℕ) :
    π/8 * (2*(k:ℝ)) ≤ ((2:ℝ)^(2*k) / 2 / ((2*k).choose k : ℝ))^2 := by
  have hc : (0 : ℝ) < (2*k).choose k := by exact_mod_cast Nat.choose_pos (by omega)
  have he : ((2:ℝ)^(2*k) / 2 / ((2*k).choose k : ℝ))^2 =
      Real.Wallis.W k * (2*k+1)/4 := by
    rw [wallis_mid]
    field_simp
    ring
  rw [he]
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Real.Wallis.le_W k) (by positivity)) (by norm_num))
  field_simp
  linarith only [Real.pi_pos]

theorem central_lower (n : ℕ) :
    leading * Real.sqrt n * n.choose (n/2) ≤ (2:ℝ)^n / 2 := by
  have hn : (0:ℝ) < n.choose (n/2) := by exact_mod_cast Nat.choose_pos (by omega)
  rw [← le_div_iff₀ hn]
  rcases Nat.even_or_odd n with ⟨k,hk⟩|⟨k,hk⟩
  · rw [show n = 2*k by omega,show 2*k/2 = k by omega]
    push_cast
    have hh := Real.sqrt_le_sqrt (central_even_scale k)
    rwa [Real.sqrt_sq (by positivity),Real.sqrt_mul (by positivity : 0 ≤ π/8)] at hh
  refine (radius_lower n).trans (le_of_eq ?_)
  rw [radius,hk,show (2*k+1)/2=k by omega,← mass_at_one (2*k+1) k,odd_height]

end

end Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
