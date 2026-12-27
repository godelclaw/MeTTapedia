import Mettapedia.Combinatorics.WitnessRigidity.CubePriceSequence

/-!
# The signed mass is at most the price of an interval
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CubePrice
open Finset IntervalBoxes
open scoped Classical

variable {k : ℤ}

theorem tails (hk : 2 ≤ k) (n : ℕ) :
    |point k (n+2)| ≤ k^(n+2) ∧ |point k (n+3)| ≤ k^(n+3) := by
  have pos : 0 ≤ k := by omega
  induction n with
  | zero =>
    have p : point k 2 = k^2 := by norm_num [point]
    have q : point k 3 = -(k^3) := by norm_num [point]; ring
    simp [p,q,abs_of_nonneg pos]
  | succ n ih =>
    refine ⟨ih.2,?_⟩
    rw [show n+1+3 = n+2+2 by omega,point]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg pos]
    apply (add_le_add (mul_le_mul_of_nonneg_left ih.1 pos) ih.2).trans
    rw [← pow_succ' k (n+2),← two_mul,pow_succ' k (n+3)]
    exact mul_le_mul_of_nonneg_right hk (pow_nonneg pos _)

theorem base (hk : 2 ≤ k) (n : ℕ) : point k n ≤ k^n := by
  match n with
  | 0 => simp [point]
  | 1 => simp [point,sq_nonneg]
  | n+2 => exact (le_abs_self _).trans (tails hk n).1

theorem top (hk : 2 ≤ k) (n : ℕ) : value k 0 n ≤ 1 := by
  rcases hk.eq_or_lt with e|e
  · subst k
    have a := small n
    omega
  cases n with
  | zero => simp [value,point]
  | succ n => exact (negative (by omega : 3 ≤ k) n).1.trans (by decide)

theorem bound (hk : 2 ≤ k) (b c : ℕ) : value k b c ≤ k^b := by
  induction b generalizing c with
  | zero => simpa using top hk c
  | succ b ih =>
    cases c with
    | zero => simpa only [value] using base hk (b+1)
    | succ c =>
      rw [pair,pow_succ']
      exact mul_le_mul_of_nonneg_left (ih c) (by omega)

end Mettapedia.Combinatorics.WitnessRigidity.CubePrice
