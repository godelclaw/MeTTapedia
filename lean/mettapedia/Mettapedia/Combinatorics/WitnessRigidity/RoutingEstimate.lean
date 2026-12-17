import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-!
# A finite union bound for sparse matching

There are g groups and l slots. Draw d choices per group independently.
An obstruction using t groups has probability at most

    choose(g,t) choose(l,t) (t/l)^(d*t).

The bounds below use integer arithmetic after the binomial estimate.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity.Routing

theorem choose_triple (g t : ℕ) : g.choose t * t^t ≤ (3*g)^t := by
  have e : (t : ℝ)^t / t.factorial ≤ (3 : ℝ)^t := by
    refine (Real.pow_div_factorial_le_exp t (Nat.cast_nonneg _) t).trans ?_
    have a := Real.exp_nat_mul 1 t
    rw [mul_one] at a
    rw [a]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  have aux : (g.choose t : ℝ) * (t : ℝ)^t ≤ (3*g : ℝ)^t := calc
    _ ≤ ((g : ℝ)^t / t.factorial) * (t : ℝ)^t :=
      mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div ..) (by positivity)
    _ = ((t : ℝ)^t / t.factorial) * (g : ℝ)^t := by ring
    _ ≤ (3 : ℝ)^t * (g : ℝ)^t := mul_le_mul_of_nonneg_right e (by positivity)
    _ = _ := by rw [mul_pow]
  exact_mod_cast aux

/-- Count assignments whose t specified groups use only t specified slots,
then include the choices of the two sets. -/
def estimate (g l d t : ℕ) := g.choose t * (l.choose t * ((t^d)^t * (l^d)^(g-t)))

theorem estimate_bound {g l a n t : ℕ} (ht : t ≤ g) (hn : t ≤ n)
    (room : 18*g*l*n^a ≤ l^(a+2)) :
    2^t * estimate g l (a+2) t ≤ (l^(a+2))^g := by
  have less : 18*g*l*t^a ≤ l^(a+2) :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn a)).trans room
  unfold estimate
  calc
    _ = (g.choose t * t^t) * (l.choose t * t^t) *
          (2*t^a)^t * (l^(a+2))^(g-t) := by
      rw [pow_add,mul_pow,mul_pow,← pow_mul t 2,pow_mul' t 2]
      ring
    _ ≤ (3*g)^t * (3*l)^t * (2*t^a)^t * (l^(a+2))^(g-t) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul (choose_triple ..) (choose_triple ..)))
    _ = (18*g*l*t^a)^t * (l^(a+2))^(g-t) := by
      rw [← mul_pow,← mul_pow]
      ring
    _ ≤ (l^(a+2))^t * (l^(a+2))^(g-t) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left less t)
    _ = _ := by rw [← pow_add,Nat.add_sub_of_le ht]

theorem geometric {f : ℕ → ℕ} {M n : ℕ} (pos : 0 < M)
    (h : ∀ t < n, 2^(t+1) * f t ≤ M) :
    (∑ t ∈ range n, f t) < M := by
  induction n generalizing f M with
  | zero => simpa
  | succ n ih =>
    let g (t : ℕ) := 2 * f (t+1)
    have e : ∑ t ∈ range n, g t < M := by
      apply ih pos
      intro t ht
      rw [show g t = 2 * f (t+1) from rfl,← mul_assoc,← pow_succ]
      exact h (t+1) (by omega)
    simp only [g,← mul_sum] at e
    rw [sum_range_succ']
    have a := h 0 (Nat.zero_lt_succ n)
    simp only [zero_add,pow_one] at a
    omega

end Mettapedia.Combinatorics.WitnessRigidity.Routing
