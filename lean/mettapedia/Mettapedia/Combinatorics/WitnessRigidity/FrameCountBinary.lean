import Mettapedia.Combinatorics.WitnessRigidity.FrameCountRatio

/-!
# The binary support threshold in every dimension
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FrameCount
open Finset Submodule Module
open scoped Classical

noncomputable section

variable {n k : ℕ} {q : ℚ}

theorem propagate {x t b c : ℚ} (a : 5 ≤ x) (h : (x+2)^2 ≤ 2*t)
    (ih : (t-x-1)*b < t) (u : c ≤ 1 + (x+1)*(b/(2*t-1))) :
    (2*t-(x+1)-1)*c < 2*t := by
  have d : 0 < t-x-1 := by nlinarith
  have e : 0 < 2*t-1 := by linarith
  have r : 0 < 2*t-(x+1)-1 := by linarith
  have s : 0 < x+1 := by linarith
  have p := mul_le_mul_of_nonneg_left h (show 0 ≤ t by linarith)
  have w : 0 < (x+2)*(x+1) := by positivity
  have y := mul_le_mul_of_nonneg_left u r.le
  apply lt_of_le_of_lt y
  have j := mul_lt_mul_of_pos_left ih (mul_pos r s)
  apply (mul_lt_mul_iff_right₀ (mul_pos d e)).mp
  have m : (t-x-1)*(2*t-1)*((2*t-(x+1)-1)*(1+(x+1)*(b/(2*t-1)))) =
      (t-x-1)*(2*t-1)*(2*t-(x+1)-1) + (2*t-(x+1)-1)*(x+1)*((t-x-1)*b) := by
    have f : (2*t-1)*(b/(2*t-1)) = b := mul_div_cancel₀ _ e.ne'
    linear_combination (t-x-1)*(2*t-(x+1)-1)*(x+1)*f
  rw [m]
  linarith only [p,w,j]

theorem binary (h : 3 ≤ n) : ((2:ℚ)^n - n - 1) * profile 2 n n < 2^n := by
  by_cases a : n < 5
  · have e : n = 3 ∨ n = 4 := by omega
    rcases e with rfl|rfl <;> norm_num [profile]
  push Not at a
  clear h
  induction a with
  | refl => norm_num [profile]
  | @step i b ih =>
    have u := profile_le (q := 2) (n := i) (by norm_num) le_rfl
    rw [pow_succ' (2:ℚ) i,Nat.cast_succ] at u ⊢
    exact propagate (by exact_mod_cast b) (exponential b) ih u

end

end Mettapedia.Combinatorics.WitnessRigidity.FrameCount
