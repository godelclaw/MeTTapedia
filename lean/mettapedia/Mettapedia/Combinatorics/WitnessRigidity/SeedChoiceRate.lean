import Mettapedia.Combinatorics.WitnessRigidity.SeedChoiceMajority
import Mathlib.Analysis.Real.Sqrt

/-!
# The growth rate of verification costs
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.SeedChoice
open Finset ParityFace Disclosure Disclosure.Strategy
open scoped Classical

def rate : ℝ := (1 + Real.sqrt 33) / 4
def factor : ℝ := rate - 1/2

theorem interval : 3/2 < rate ∧ rate < 2 := by
  have he := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 33)
  have hn := Real.sqrt_nonneg 33
  unfold rate
  constructor <;> nlinarith

theorem factor_one : 1 ≤ factor := by unfold factor; linarith [interval.1]

theorem root : factor * (2 * rate) = 4 := by
  unfold factor rate
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 33)]

theorem estimate (h : ℕ) :
    ((totals h).1 : ℝ) ≤ (2 * rate)^h ∧ ((totals h).2 : ℝ) ≤ factor * (2 * rate)^h := by
  induction h with
  | zero => simpa [totals] using factor_one
  | succ h ih =>
    simp only [totals,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,pow_succ]
    constructor
    · unfold factor at *
      nlinarith [ih.1,ih.2]
    calc
      _ ≤ 4 * (2 * rate)^h := by gcongr; exact ih.1
      _ = _ := by linear_combination -(2 * rate)^h * root

theorem upper (h : ℕ) : (budget h : ℝ) ≤ 2 * factor * rate^h := by
  have hr : 0 < rate := by linarith [interval.1]
  have hl : (largest h : ℝ) ≤ factor * (2 * rate)^h := by
    obtain ⟨ha,hb⟩ := estimate h
    rw [largest,Nat.cast_max]
    exact max_le (ha.trans (le_mul_of_one_le_left (by positivity) factor_one)) hb
  have hm : budget h * 2^h ≤ 2 * largest h := Nat.div_mul_le_self ..
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^h by positivity)
  calc
    _ ≤ 2 * (largest h : ℝ) := by exact_mod_cast hm
    _ ≤ 2 * (factor * (2 * rate)^h) := mul_le_mul_of_nonneg_left hl (by norm_num)
    _ = _ := by rw [mul_pow]; ring

theorem ratio (c : ℕ) : ∃ h, c * budget h < 2^h := by
  have hr : 0 < rate := by linarith [interval.1]
  have hc : 0 < ((c:ℝ)+1) * (2 * factor) := by have := factor_one; positivity
  obtain ⟨h,hh⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hc)
    (show rate / 2 < 1 by linarith [interval.2])
  rw [div_pow,div_lt_div_iff₀ (by positivity) hc] at hh
  have hu : (c:ℝ) * budget h < 2^h := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (upper h) (Nat.cast_nonneg c))
    nlinarith [show 0 < rate^h * (2 * factor) by have := factor_one; positivity]
  exact ⟨h,by exact_mod_cast hu⟩

end Mettapedia.Combinatorics.WitnessRigidity.SeedChoice
