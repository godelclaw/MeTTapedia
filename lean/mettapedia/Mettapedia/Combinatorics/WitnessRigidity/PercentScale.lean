import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mettapedia.Combinatorics.WitnessRigidity.PercentSurplus

/-!
# One scale for all the local profile inequalities
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PercentRead
open Finset CrossRead CrossMass SkipLaw
open scoped Classical

noncomputable section

def precision (b : ℕ) := 1000000 * (b^2+1)
def amplitude (b c : ℕ) := 2000000 * precision b ^ 2 * (c+1)

theorem precise (b : ℕ) : 1 ≤ precision b := by unfold precision; omega
theorem amplitude_pos (b c : ℕ) : 0 < amplitude b c := by unfold amplitude precision; positivity

variable {b c n : ℕ} {z : ℝ}

theorem scale (hn : 0 < n) (hz : 1 ≤ z) (hh : (amplitude b c : ℝ) * z ≤ n) :
    ∃ ε θ : ℝ, 0 ≤ ε ∧ c * z ≤ ε ∧ z ≤ ε ∧ 1000000 * (b : ℝ)^2 * ε ≤ n ∧
      0 < θ ∧ |θ| * 179 ≤ 1/2 ∧ 128164 * θ^2 * n + 2*z ≤ θ*ε := by
  let T : ℝ := precision b
  have ht : 1 ≤ T := by unfold T; exact_mod_cast precise b
  have hp : 0 < T := by linarith
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hz' : 0 ≤ z := by linarith
  have hh' : 2000000 * T ^ 2 * (c+1) * z ≤ n := by
    simpa only [amplitude,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,Nat.cast_pow,T]
      using hh
  have h₁ : 2000000 * T ^ 2 * z ≤ n := by
    linarith only [hh',mul_nonneg (sq_nonneg T) (mul_nonneg (Nat.cast_nonneg (α := ℝ) c) hz')]
  have h₂ : T ≤ 2000000*T^2 := by nlinarith
  have h₃ : (c : ℝ) * z * T ≤ n := by
    linarith only [hh',mul_nonneg (sq_nonneg T) hz',
      mul_le_mul_of_nonneg_right h₂ (mul_nonneg (Nat.cast_nonneg (α := ℝ) c) hz')]
  have h₄ : 1000000 * (b : ℝ)^2 ≤ T := by
    unfold T precision
    push_cast
    linarith
  refine ⟨n/T,1/(300000*T),by positivity,(le_div_iff₀ hp).mpr h₃,
    (le_div_iff₀ hp).mpr ?_,?_,by positivity,?_,?_⟩
  · linarith only [h₁,mul_le_mul_of_nonneg_right h₂ hz']
  · rw [← mul_div_assoc,div_le_iff₀ hp]
    exact (mul_le_mul_of_nonneg_right h₄ hn'.le).trans_eq (mul_comm _ _)
  · rw [abs_of_pos (by positivity)]
    field_simp
    linarith
  · field_simp
    linarith only [h₁,hn']

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
