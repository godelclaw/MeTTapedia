import Mettapedia.Combinatorics.WitnessRigidity.BalanceSequence

/-!
# Exact cost from generalized Fibonacci numbers

Evaluate the total weight of the union by subtracting the weight
of the all-failure region from that of the whole cube. Positive
and negative translates use the same pair of coefficients.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan

namespace Diagram

variable {K : Type*} [Field K]
  {m n s : ℕ} {u : ℤ → K} {i j : ℤ}

def fib (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n+2 => fib m (n+1) + m * fib m n

def oddCost (m r : ℕ) := fib m (2*r+1) + 2*m*fib m (2*r)

def evenCost (m r : ℕ) := (m+1)*fib m (2*r+2)

theorem Recurs.right (h : Recurs m u) (n : ℕ) (i : ℤ) :
    u (i+↑(n+1)) = (fib m (n+1):K) * u (i+1) + (m:K) * fib m n * u i := by
  induction n using Nat.twoStepInduction with
  | zero => simp [fib]
  | one =>
    rw [show i+↑(1+1:ℕ) = i+1+1 by omega,h (i+1)]
    simp [fib]
  | more n ih ik =>
    rw [show i+↑(n+2+1) = i+↑(n+1+1)+1 by omega,h (i+↑(n+1+1)),
      show i+↑(n+1+1)-1 = i+↑(n+1) by omega,ik,ih]
    simp only [fib,Nat.cast_add,Nat.cast_mul]
    ring

theorem Recurs.left (h : Recurs m u) (n : ℕ) (i : ℤ) :
    (m:K)^(n+1) * u (i-↑(n+1)) = (-1:K)^n *
      ((fib m (n+1):K) * (u (i+1)-u i) - (m:K) * fib m n * u i) := by
  have e (k : ℕ) : (m:K)^(k+2) * u (i-↑(k+2)) =
      (m:K) * ((m:K)^k * u (i-↑k)) - (m:K)^(k+1) * u (i-↑(k+1)) := by
    have r := h (i-↑(k+1))
    rw [show i-↑(k+1)+1 = i-↑k by omega,show i-↑(k+1)-1 = i-↑(k+2) by omega] at r
    rw [r,pow_succ,pow_succ]
    ring
  induction n using Nat.twoStepInduction with
  | zero => simp [fib,h i]
  | one =>
    rw [e 0]
    simp [fib,h i]
  | more n ih ik =>
    rw [e (n+1),ih,ik]
    simp only [fib,Nat.cast_add,Nat.cast_mul,pow_succ]
    ring

theorem Recurs.odd (h : Recurs m u) (i : ℤ) (r : ℕ) :
    u (i+↑(2*r+1)) - (m:K)^(2*r+1) * u (i-↑(2*r+1)) =
      (oddCost m r:K) * u i := by
  rw [h.right (2*r),h.left (2*r),pow_mul]
  simp only [neg_sq,one_pow,one_mul,oddCost,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem Recurs.even (h : Recurs m u) (i : ℤ) (r : ℕ) :
    u (i+↑(2*r+2)) - (m:K)^(2*r+2) * u (i-↑(2*r+2)) =
      (fib m (2*r+2):K) * (2*u (i+1)-u i) := by
  rw [h.right (2*r+1),h.left (2*r+1),pow_succ (-1:K),pow_mul]
  simp only [neg_sq,one_pow,one_mul]
  ring

theorem dual_zero (m : ℕ) : (dual m 0:K) = 1 := rfl

theorem dual_two (m : ℕ) : (dual m 2:K) = 1 := forward_two _

theorem dual_one (m : ℕ) : (dual m 1:K) = 1 - m := rfl

variable [LinearOrder K] [IsStrictOrderedRing K]

theorem dual_odd (h : 2 ≤ m) (r : ℕ) :
    dual m (0+↑(2*r+1)) - (m:K)^(2*r+1) * dual m (0-↑(2*r+1)) = (oddCost m r:K) := by
  rw [(dual_bounded h).step.odd,dual_zero,mul_one]

theorem dual_even (h : 2 ≤ m) (r : ℕ) :
    dual m (1+↑(2*r+2)) - (m:K)^(2*r+2) * dual m (1-↑(2*r+2)) = (evenCost m r:K) := by
  rw [(dual_bounded h).step.even,show (1:ℤ)+1 = 2 by rfl,dual_two,dual_one]
  simp only [evenCost,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
  ring

end Diagram

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
