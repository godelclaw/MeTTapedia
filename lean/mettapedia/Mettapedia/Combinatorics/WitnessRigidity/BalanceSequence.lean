import Mathlib.Tactic.Linarith
import Mettapedia.Combinatorics.WitnessRigidity.OutsideBiases

/-!
# A two-sided recurrence for nonnegative subcube representations

The variable measures free groups minus groups pinned to fail.
Moving one step to the right frees a group. This splits into one
success and m first-failure cases. The sequence is bounded above
by one in both directions and reaches one at zero and two.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan

namespace Diagram

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {m n s : ℕ} {u : ℤ → K} {i j : ℤ}

def Recurs (m : ℕ) (u : ℤ → K) := ∀ i, u (i+1) = u i + m * u (i-1)

structure Bounded (m : ℕ) (u : ℤ → K) : Prop where
  step : Recurs m u
  bound : ∀ i, u i ≤ 1

def forward (x : K) : ℕ → K
  | 0 => 1
  | 1 => 1-x
  | n+2 => forward x (n+1) + x * forward x n

def backward (x : K) : ℕ → K
  | 0 => 1
  | 1 => -1
  | n+2 => (backward x n - backward x (n+1)) / x

def dual (m : ℕ) : ℤ → K
  | .ofNat n => forward m n
  | .negSucc n => backward m (n+1)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem forward_two (x : K) : forward x 2 = 1 := by simp [forward]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem forward_period (n : ℕ) :
    forward (2:K) n = 1 ∨ forward (2:K) n = -1 := by
  have e (k : ℕ) : forward (2:K) (k+1) = -forward (2:K) k := by
    induction k with
    | zero => simp [forward]; ring
    | succ k ih => rw [forward,ih]; ring
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih => rw [e]; rcases ih with g|g <;> simp [g]

theorem forward_negative (x : K) (h : 3 ≤ x) (n : ℕ) :
    forward x (n+3) ≤ 0 := by
  have h3 : forward x 3 = 1 + x * (1-x) := by rw [forward,forward_two,forward]
  have h4 : forward x 4 = 1 + x * (2-x) := by rw [forward,h3,forward_two]; ring
  induction n using Nat.twoStepInduction with
  | zero => rw [h3]; nlinarith
  | one => rw [h4]; nlinarith
  | more n ih ik =>
    rw [forward]
    exact add_nonpos ik (mul_nonpos_of_nonneg_of_nonpos (by linarith) ih)

theorem forward_le (h : 2 ≤ m) (n : ℕ) : forward (m:K) n ≤ 1 := by
  rcases h.eq_or_lt with rfl|e
  · rw [Nat.cast_ofNat]
    rcases forward_period (K := K) n with g|g <;> norm_num [g]
  have r : 3 ≤ (m : K) := by exact_mod_cast e
  match n with
  | 0 => exact le_rfl
  | 1 => rw [forward]; linarith
  | 2 => exact (forward_two _).le
  | n+3 => exact (forward_negative _ r n).trans zero_le_one

theorem backward_bounds (x : K) (h : 2 ≤ x) (n : ℕ) :
    -1 ≤ backward x n ∧ backward x n ≤ 1 := by
  have p : 0 < x := by linarith
  induction n using Nat.twoStepInduction with
  | zero => simp [backward]
  | one => simp [backward]
  | more n ih ik =>
    rw [backward,le_div_iff₀ p,div_le_iff₀ p]
    constructor <;> linarith [ih.1,ih.2,ik.1,ik.2]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem dual_pos (m n : ℕ) : dual m (n:ℤ) = forward (m:K) n := rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem dual_neg (m n : ℕ) : dual m (-(n:ℤ)) = backward (m:K) n := by
  cases n <;> rfl

theorem dual_bounded (h : 2 ≤ m) : Bounded m (dual m : ℤ → K) where
  step := by
    have ne : (m:K) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    rintro (n|n)
    · cases n with
      | zero => change forward (m:K) 1 = forward (m:K) 0 + m * backward (m:K) 1
                simp [forward,backward,sub_eq_add_neg]
      | succ n =>
        change dual m (↑(n+1)+1) = dual m ↑(n+1) + (m:K) * dual m (↑(n+1)-1)
        rw [show (↑(n+1)+1 : ℤ) = ↑(n+2) by omega,show (↑(n+1)-1 : ℤ) = ↑n by omega,
          dual_pos,dual_pos,dual_pos,forward]
    change dual m (-↑(n+1)+1) = dual m (-↑(n+1)) + (m:K) * dual m (-↑(n+1)-1)
    rw [show (-↑(n+1)+1 : ℤ) = -↑n by omega,show (-↑(n+1)-1 : ℤ) = -↑(n+2) by omega,
      dual_neg,dual_neg,dual_neg,backward,mul_div_cancel₀ _ ne]
    ring
  bound := by
    rintro (n|n)
    · exact forward_le h n
    exact (backward_bounds (m:K) (by exact_mod_cast h) (n+1)).2

end Diagram

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
