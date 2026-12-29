import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mettapedia.Combinatorics.WitnessRigidity.PercentCapacity

/-!
# An explicit exponential rate after the polynomial record cost
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PercentRead
open Finset CrossRead CrossMass SkipLaw
open scoped Classical

noncomputable section

def divisor (b c : ℕ) := amplitude b c * (200 + (b+1) + 2 * fields b c)

theorem divisor_pos (b c : ℕ) : 0 < divisor b c :=
  Nat.mul_pos (amplitude_pos _ _) (by omega)

theorem log_cost {n t : ℝ} (ht : 1 ≤ t) (hn : t^2 ≤ n) :
    1 ≤ n / t ∧ Real.log (n+1) ≤ 2 * (n / t) := by
  have hp : 0 < t := by linarith
  have hh : t ≤ n/t := (le_div_iff₀ hp).mpr (by rwa [← sq])
  have hg : 0 < n+1 := by linarith [sq_nonneg t]
  have hu := Real.log_le_sub_one_of_pos (div_pos hg hp)
  rw [Real.log_div hg.ne' hp.ne',add_div] at hu
  have he : 1/t ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  exact ⟨ht.trans hh,by linarith only [hu,hh,he,Real.log_le_sub_one_of_pos hp]⟩

theorem log_states {q n t : ℕ} (ht : 0 < t) (hq : 0 < q) (hl : q ≤ 2 ^ (n / t)) :
    Real.log (q : ℝ) ≤ n / (t : ℝ) := by
  have hp : (0 : ℝ) < t := by exact_mod_cast ht
  have hh : (q : ℝ) ≤ 2 ^ (n / t) := by exact_mod_cast hl
  have hu := Real.log_le_log (by positivity) hh
  rw [Real.log_pow] at hu
  have hn : ((n / t : ℕ) : ℝ) ≤ n / (t : ℝ) := by
    rw [le_div_iff₀ hp]
    exact_mod_cast Nat.div_mul_le_self n t
  exact hu.trans ((mul_le_of_le_one_right (Nat.cast_nonneg _)
    (by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)] :
      Real.log (2:ℝ) ≤ 1)).trans hn)

theorem exponent {b c q n : ℕ} (hn : divisor b c ^ 2 ≤ n) (hq : 0 < q)
    (hu : (n : ℝ) < amplitude b c *
      (200 + ((b+1 : ℕ) : ℝ) * Real.log (q : ℝ) + fields b c * Real.log (n+1))) :
    2 ^ (n / divisor b c) < q := by
  by_contra! hh
  have ht := divisor_pos b c
  have hp : (0:ℝ) < divisor b c := by exact_mod_cast ht
  have he := log_states ht hq hh
  obtain ⟨h₁,h₂⟩ := log_cost (t := divisor b c) (n := n)
    (by exact_mod_cast ht) (by exact_mod_cast hn)
  have hc : (divisor b c : ℝ) =
      amplitude b c * (200 + ((b+1 : ℕ) : ℝ) + 2 * fields b c) := by
    simp [divisor]
  apply (not_le_of_gt hu)
  let r := (n : ℝ) / divisor b c
  calc
    _ ≤ amplitude b c * (200*r + ((b+1 : ℕ) : ℝ) * r + fields b c * (2*r)) := by
      exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (by unfold r; linarith only [h₁])
        (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (b+1))))
        (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (fields b c)))) (Nat.cast_nonneg (amplitude b c))
    _ = divisor b c * r := by rw [hc]; ring
    _ = _ := mul_div_cancel₀ _ hp.ne'

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
