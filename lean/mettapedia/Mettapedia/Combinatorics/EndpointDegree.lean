import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Degree normalization of a finite family of edges

Each edge has two endpoints. Different edges may have the same endpoints,
and a loop contributes two incidences. The normalized quadratic bound
uses the endpoint degrees, including these multiplicities.
-/

set_option autoImplicit false
noncomputable section

namespace Mettapedia.Combinatorics.EndpointDegree

open Finset

variable {V E : Type*} [DecidableEq V]

def degree (F : Finset E) (src dst : E → V) (v : V) : ℕ :=
  (F.filter (fun e => src e = v)).card + (F.filter (fun e => dst e = v)).card

private theorem sum_endpoint [Fintype V] (F : Finset E) (src : E → V) (f : V → ℝ) :
    (∑ e ∈ F, f (src e)) = ∑ v : V, ((F.filter (fun e => src e = v)).card : ℝ) * f v := by
  classical
  rw [← sum_fiberwise F src (fun e => f (src e))]
  apply sum_congr rfl
  intro v _
  calc
    _ = ∑ _e ∈ F.filter (fun e => src e = v), f v :=
      sum_congr rfl (fun e he => congrArg f (mem_filter.mp he).2)
    _ = _ := by simp

/-- The symmetric degree-normalized edge form is bounded by counting mass. -/
theorem abs_sum_normalized_le [Fintype V] (F : Finset E) (src dst : E → V) (x : V → ℝ) :
    |∑ e ∈ F, 2 * (x (src e) / Real.sqrt (degree F src dst (src e))) *
        (x (dst e) / Real.sqrt (degree F src dst (dst e)))| ≤ ∑ v : V, (x v)^2 := by
  let a (v : V) := x v / Real.sqrt (degree F src dst v)
  have hmass (v : V) : (degree F src dst v : ℝ) * (a v)^2 ≤ (x v)^2 := by
    by_cases hv : degree F src dst v = 0
    · simpa only [hv, Nat.cast_zero, zero_mul] using sq_nonneg (x v)
    · have hp : (0 : ℝ) < (degree F src dst v : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hv
      dsimp only [a]
      rw [div_pow, Real.sq_sqrt hp.le]
      field_simp
      exact le_rfl
  calc
    _ ≤ ∑ e ∈ F, |2 * a (src e) * a (dst e)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ e ∈ F, ((a (src e))^2 + (a (dst e))^2) := by
      apply sum_le_sum
      intro e _
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith only [sq_nonneg (|a (src e)| - |a (dst e)|), sq_abs (a (src e)), sq_abs (a (dst e))]
    _ = ∑ v : V, (degree F src dst v : ℝ) * (a v)^2 := by
      rw [sum_add_distrib, sum_endpoint F src (fun v => (a v)^2),
        sum_endpoint F dst (fun v => (a v)^2), ← sum_add_distrib]
      simp only [degree, Nat.cast_add, add_mul]
    _ ≤ _ := sum_le_sum (fun v _ => hmass v)

end Mettapedia.Combinatorics.EndpointDegree
