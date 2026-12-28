import Mettapedia.Combinatorics.WitnessRigidity.AdviceDiagonalTail

/-!
# Every finite observation has a realization by a finite table and a fixed default
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AdviceDiagonal
open Finset
open scoped Classical

variable {X Y : ℕ → Type*} {H : ∀ n, Y n → X n → Prop}

noncomputable section

def EventuallyEqual (x y : ∀ n, X n) := ∃ b, ∀ n ≥ b, x n = y n

def FiniteFailure (Q : (∀ n, X n) → Prop) :=
  ∀ x, ¬ Q x → ∃ b, ∀ y, (∀ n < b, y n = x n) → ¬ Q y

theorem finite_extension (x z : ∀ n, X n) (b : ℕ) :
    ∃ y, (∀ n < b, y n = x n) ∧ EventuallyEqual y z :=
  ⟨fun n => if n < b then x n else z n,
    fun _ h => ite_eq_left h,b,fun _ h => ite_eq_right (not_lt.mpr h)⟩

theorem dense {Q : (∀ n, X n) → Prop} (hq : FiniteFailure Q)
    (z : ∀ n, X n) (hz : ∀ y, EventuallyEqual y z → Q y) : ∀ x, Q x := by
  intro x
  by_contra hn
  obtain ⟨b,hb⟩ := hq x hn
  obtain ⟨y,hy,he⟩ := finite_extension x z b
  exact hb y hy (hz y he)

theorem indistinguishable (h : Often H) (P : ℕ → ∀ n, Y n)
    (z : ∀ n, X n) (b : ℕ) (Q : (∀ n, X n) → Prop)
    (hq : ∀ x y, (∀ n < b, x n = y n) → (Q x ↔ Q y)) :
    ∃ x, (Q x ↔ Q z) ∧ ∀ p N, ∃ n ≥ N, ¬ H n (P p n) (x n) := by
  obtain ⟨x,he,hx⟩ := h P z b
  exact ⟨x,hq _ _ he,hx⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.AdviceDiagonal
