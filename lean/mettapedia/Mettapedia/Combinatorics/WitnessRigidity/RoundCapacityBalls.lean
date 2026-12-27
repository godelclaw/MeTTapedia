import Mettapedia.Combinatorics.WitnessRigidity.BudgetTransportAdaptive

/-!
# Stable replies in directed balls

One observation can reveal arbitrarily many bits. The relevant parameter
here is how often the answer can change along directed paths.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RoundCapacity
open Finset Priced Disclosure
open scoped Classical

variable {X Y V W I : Type*} {n m k : ℕ}

/-- A directed path of cost at most the indicated budget. -/
structure Balls (X : Type*) where
  near : X → ℕ → X → Prop
  refl : ∀ x n, near x n x
  join : ∀ {x y z a b c}, near x a y → near y b z → a + b ≤ c → near x c z

variable (B : Balls X)

theorem Balls.widen {x y : X} (h : B.near x n y) (le : n ≤ m) : B.near x m y :=
  B.join h (B.refl y 0) (by simpa using le)

/-- Unequal replies decrease a potential. Equal replies need no comparison. -/
def Falls (q : X → Y) (score : X → ℕ) :=
  ∀ ⦃x y : X⦄ ⦃r : ℕ⦄, B.near x r y → q y ≠ q x → score y < score x

/-- A given radius can be made stable by paying it at most once per drop. -/
theorem stabilize {q : X → Y} {score : X → ℕ} (h : Falls B q score) (r : ℕ)
    (x : X) (bound : score x ≤ m) :
    ∃ z, B.near x (m * r) z ∧ ∀ y, B.near z r y → q y = q z := by
  induction m generalizing x with
  | zero =>
    refine ⟨x, B.refl _ _, fun y hy => ?_⟩
    by_contra ne
    have := h hy ne
    omega
  | succ m ih =>
    by_cases ok : ∀ y, B.near x r y → q y = q x
    · exact ⟨x, B.refl _ _, ok⟩
    push Not at ok
    obtain ⟨y, hy, ne⟩ := ok
    obtain ⟨z, hz, eq⟩ := ih y (by have := h hy ne; omega)
    exact ⟨z, B.join hy hz (by rw [Nat.succ_mul, Nat.add_comm]), eq⟩

theorem subball {q : X → Y} {score : X → ℕ} (h : Falls B q score) (x : X)
    (bound : score x ≤ m) (n : ℕ) :
    ∃ z, B.near x (n - n / (m + 1)) z ∧
      ∀ y, B.near z (n / (m + 1)) y → q y = q z := by
  obtain ⟨z, hz, eq⟩ := stabilize B h (n / (m + 1)) x bound
  have le := Nat.mul_div_le n (m + 1)
  rw [Nat.succ_mul] at le
  exact ⟨z, B.widen hz (by omega), eq⟩

end Mettapedia.Combinatorics.WitnessRigidity.RoundCapacity
