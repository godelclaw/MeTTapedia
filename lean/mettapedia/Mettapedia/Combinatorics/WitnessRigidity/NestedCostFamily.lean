import Mettapedia.Combinatorics.WitnessRigidity.NestedCostDecode

/-!
# Polynomial size exactly at a logarithmic negation allowance
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.NestedCost
open Finset InversionBatches SharedNot GateBudget DisjunctionCost
open scoped Classical

variable {X Y Z : Type*}

noncomputable section

/-- A fixed power bound including at input length zero. -/
def Poly (s : ℕ → ℕ) := ∃ d : ℕ, ∀ n : ℕ, s n ≤ (n+2)^d

variable {a b k : ℕ → ℕ}

theorem Poly.smaller (hb : Poly b) (h : ∀ n, a n ≤ b n) : Poly a := by
  obtain ⟨d,hd⟩ := hb
  exact ⟨d,fun n => (h n).trans (hd n)⟩

theorem Poly.times (ha : Poly a) (hb : Poly b) : Poly (fun n => a n * b n) := by
  obtain ⟨d,hd⟩ := ha
  obtain ⟨e,he⟩ := hb
  exact ⟨d+e,fun n => by rw [pow_add]; exact Nat.mul_le_mul (hd n) (he n)⟩

theorem Poly.plus (ha : Poly a) (hb : Poly b) : Poly (fun n => a n + b n) := by
  obtain ⟨d,hd⟩ := ha
  obtain ⟨e,he⟩ := hb
  refine ⟨max d e+1,fun n => ?_⟩
  have hh := (hd n).trans (Nat.pow_le_pow_right (by omega) (le_max_left d e))
  have hg := (he n).trans (Nat.pow_le_pow_right (by omega) (le_max_right d e))
  rw [pow_succ]
  apply (Nat.add_le_add hh hg).trans
  rw [← mul_two]
  exact Nat.mul_le_mul_left _ (by omega)

theorem span_bound (n : ℕ) : n < span n := by
  induction n with
  | zero => decide
  | succ n ih => rw [twice]; omega

variable {D : ℕ → Type*} (S : (n : ℕ) → Pool (D n)) (f : (n : ℕ) → D n → Bool)

/-- Pointwise budgets. The circuits and the rank maps may both depend
on the length, without an algorithm for producing their descriptions. -/
theorem polynomial_iff (hlog : Poly (fun n => span (k n))) :
    (∃ s, Poly s ∧ ∀ n, Budget (S n) (f n) (k n) (s n)) ↔
    (∃ b, Poly b ∧ ∀ n, Nested (S n) (f n) (k n) (b n)) := by
  constructor
  · rintro ⟨s,hs,h⟩
    have hk : Poly k := hlog.smaller fun n => (span_bound _).le
    exact ⟨_,hs.plus hk,fun n => encode (h n)⟩
  · rintro ⟨b,hb,h⟩
    have h₂ : Poly (fun _ => 2) := ⟨1,by intro n; simp⟩
    exact ⟨fun n => total (k n) (b n),(hlog.times (hb.plus h₂)).smaller
      (fun _ => total_le _ _),fun n => decode (h n)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.NestedCost
