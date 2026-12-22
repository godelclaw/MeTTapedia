import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Logarithmic sums for a finite packing
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Orbit
open Finset Real

theorem tangent {w u N W : ℝ} (a : 0 < w) (b : 0 < u) (n : 0 < N) (t : 0 < W) :
    w * (log u - log w) ≤ w * (log N - log W) + (W / N * u - w) := by
  have e := log_le_sub_one_of_pos (show 0 < u * W / (w * N) by positivity)
  rw [log_div (by positivity) (by positivity),log_mul b.ne' t.ne',log_mul a.ne' n.ne'] at e
  have r : w * (u * W / (w * N)) = W / N * u := by field_simp
  have q := mul_le_mul_of_nonneg_left e a.le
  rw [mul_sub,mul_sub,r,mul_one] at q
  linarith

theorem weighted {X : Type*} (S : Finset X) (w u : X → ℝ) (N W : ℝ)
    (a : ∀ x ∈ S, 0 < w x) (b : ∀ x ∈ S, 0 < u x) (n : 0 < N) (t : 0 < W)
    (total : ∑ x ∈ S, w x = W) (bound : ∑ x ∈ S, u x ≤ N) :
    (∑ x ∈ S, w x * log (u x)) - (∑ x ∈ S, w x * log (w x)) ≤ W * (log N - log W) := by
  have e := sum_le_sum (s := S) (fun x hx => tangent (a x hx) (b x hx) n t)
  simp only [mul_sub,sum_sub_distrib,sum_add_distrib,← sum_mul,← mul_sum,total] at e
  have r := mul_le_mul_of_nonneg_left bound (show 0 ≤ W / N by positivity)
  rw [div_mul_cancel₀ _ n.ne'] at r
  linarith

theorem average {X : Type*} (S : Finset X) (f : X → ℕ) (N : ℕ) (a : 0 < #S)
    (b : ∀ x ∈ S, 0 < f x) (n : 0 < N) (bound : ∑ x ∈ S, f x ≤ N^2) :
    ∑ x ∈ S, log (f x) ≤ (#S : ℝ) * (2 * log N - log #S) := by
  have e := weighted S (fun _ => 1) (fun x => f x) (N^2) #S (by simp)
    (fun x hx => by exact_mod_cast b x hx) (by positivity) (by positivity) (by simp)
    (by exact_mod_cast bound)
  simpa [log_pow] using e

end Mettapedia.Combinatorics.WitnessRigidity.Orbit
