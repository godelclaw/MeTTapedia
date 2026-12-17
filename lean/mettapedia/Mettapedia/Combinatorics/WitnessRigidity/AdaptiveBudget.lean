import Mathlib.Analysis.Real.Sqrt
import Mettapedia.Combinatorics.WitnessRigidity.AdaptiveBalance

/-!
# A uniform additive constant in the query bound
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Adaptive

open Observation

variable {n k q : ℕ}

def Room (q n : ℕ) := (n : ℝ) ≤ (Real.sqrt (3^q) + 3/2)^2

theorem starts (h : n ≤ 3^q) : Room q n := by
  have t : (n : ℝ) ≤ 3^q := by exact_mod_cast h
  unfold Room
  nlinarith [Real.sqrt_nonneg (3^q),Real.sq_sqrt (show (0:ℝ) ≤ 3^q by positivity)]

theorem ends (h : Room 0 n) : n ≤ 6 := by
  unfold Room at h
  rw [pow_zero,Real.sqrt_one] at h
  by_contra! a
  have : (7:ℝ) ≤ n := by exact_mod_cast a
  linarith

theorem child (h : Room (q+1) n)
    (low : (3*(k:ℤ)-n)^2 < 4*(n:ℤ)) : Room q k := by
  have p := Real.sqrt_nonneg ((3:ℝ)^q)
  have t := Real.sq_sqrt (show (0:ℝ) ≤ 3^q by positivity)
  have b := Real.sqrt_nonneg ((3:ℝ)^(q+1))
  have v := Real.sq_sqrt (show (0:ℝ) ≤ 3^(q+1) by positivity)
  conv_rhs at v => rw [pow_succ]
  have mul : 5 * Real.sqrt (3^(q+1)) ≤ 9 * Real.sqrt (3^q) := by
    nlinarith [show (0:ℝ) ≤ 3^q by positivity]
  have z : (3*(k:ℝ)-n)^2 < 4*(n:ℝ) := by exact_mod_cast low
  unfold Room at *
  have gap : 3*(k:ℝ)-n < 2*(Real.sqrt (3^(q+1))+3/2) := by
    by_contra! e
    nlinarith
  nlinarith

theorem six (h : n ≤ 6) (low : (3*(k:ℤ)-n)^2 < 4*(n:ℤ)) : k ≤ 3 := by
  by_contra! hk
  have : (6:ℤ) ≤ 3*k-n := by omega
  nlinarith

end Adaptive
end Mettapedia.Combinatorics.WitnessRigidity
