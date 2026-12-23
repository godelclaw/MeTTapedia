import Mettapedia.Combinatorics.WitnessRigidity.RandomChoiceUniform
import Mathlib.Algebra.Order.Ring.Pow

/-!
# Elementary bounds on missing a common choice
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.RandomChoice
open Finset
open scoped Classical


theorem shrink {p : ℚ} (hp : 0 ≤ p) (hu : p ≤ 1) {q : ℕ} (h : 3 ≤ q*p) :
    (1-p)^q ≤ 1/4 := by
  have hn := sub_nonneg.mpr hu
  have h₁ : 4 ≤ (1+p)^q := (show 4 ≤ 1 + q*p by linarith).trans
    (one_add_mul_le_pow (by linarith) q)
  have h₂ : (1-p)^q * (1+p)^q ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg hn (by linarith)) (by nlinarith [sq_nonneg p])
  have := (mul_le_mul_of_nonneg_left h₁ (pow_nonneg hn q)).trans h₂
  linarith

variable {t : ℕ}

theorem abundant (ht : 10 ≤ t) : (3:ℚ) ≤ ↑(2^t : ℕ) * ((3/4 : ℚ)^(2*t)) := by
  rw [Nat.cast_pow,Nat.cast_ofNat,pow_mul,← mul_pow]
  exact (show (3:ℚ) ≤ (2 * (3/4)^2)^10 by norm_num).trans
    (pow_le_pow_right₀ (by norm_num) ht)

theorem row_small (ht : 10 ≤ t) :
    ((3/4 : ℚ)^(2*t))^(2^t) ≤ (1/4 : ℚ)^t := by
  have hq : 3 ≤ 2^t := (show 3 ≤ (2:ℕ)^10 by decide).trans (Nat.pow_le_pow_right (by decide) ht)
  have he := pow_le_pow_of_le_one (show 0 ≤ (3/4 : ℚ)^(2*t) by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num)) hq
  apply he.trans
  rw [pow_mul,← pow_mul ((3/4 : ℚ)^2) t 3,pow_mul']
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem col_small (ht : 10 ≤ t) :
    (1 - (3/4 : ℚ)^(2*t))^(t*2^t) ≤ (1/4 : ℚ)^t := by
  have h : (3/4 : ℚ)^(2*t) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [pow_mul']
  exact pow_le_pow_left₀ (pow_nonneg (sub_nonneg.mpr h) _)
    (shrink (by positivity) h (abundant ht)) t

end Mettapedia.Combinatorics.WitnessRigidity.RandomChoice
