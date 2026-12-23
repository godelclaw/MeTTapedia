import Mathlib.Data.Int.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Range

/-!
# A line of integer clocks with doubling rates

Count a discrepancy once per link, in units of single ticks.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.PathRepair
open Finset
open scoped Classical


abbrev Clock := ℕ → ℤ

def drift (x : Clock) (i : ℕ) := x (i+1) - 2*x i

def bill (n : ℕ) (x : Clock) := ∑ i ∈ range n, (drift x i).natAbs

def radius (n : ℕ) := (n+1)/2

def target : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n+2 => 4 * target n + 1

theorem bill_next (n : ℕ) (x : Clock) :
    bill (n+1) x = bill n x + (x (n+1)-2*x n).natAbs := by
  exact sum_range_succ _ _

theorem target_bound (n : ℕ) : 0 ≤ target n ∧ target n < 2^n := by
  match n with
  | 0 => decide
  | 1 => decide
  | n+2 =>
    have h := target_bound n
    rw [target,pow_succ,pow_succ]
    omega

theorem positive {n : ℕ} (hn : 0 < n) : 0 < target n := by
  match n with
  | 1 => decide
  | n+2 =>
    rw [target]
    have h := target_bound n
    omega

theorem pair (a x y z : ℤ) :
    (x-a).natAbs + 1 ≤ (y-2*x).natAbs + (z-2*y).natAbs + (z-(4*a+1)).natAbs := by
  omega

theorem distance (n : ℕ) (x : Clock) :
    radius n ≤ bill n x + (x n - target n).natAbs := by
  match n with
  | 0 => exact Nat.zero_le _
  | 1 =>
    have h := bill_next 0 x
    change 1 ≤ bill (0+1) x + (x (0+1) - 1).natAbs
    omega
  | n+2 =>
    have he : radius (n+2) = radius n + 1 := by unfold radius; omega
    rw [he,bill_next,bill_next,target]
    change radius n + 1 ≤ bill n x + (x (n+1)-2*x n).natAbs +
      (x (n+1+1)-2*x (n+1)).natAbs + (x (n+1+1)-(4*target n + 1)).natAbs
    have hp := pair (target n) (x n) (x (n+1)) (x (n+1+1))
    have ih := distance n x
    omega

end Mettapedia.Combinatorics.WitnessRigidity.PathRepair
