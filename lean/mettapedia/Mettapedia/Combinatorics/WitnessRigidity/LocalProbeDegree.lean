import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# Testing functions by weighted finite differences
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.LocalProbe
open scoped Classical
open Finset
variable {X J K : Type*} [Field K] {S : Finset X} {move : J → X → X}
  {weight : J → X → K} {d : ℕ} {p q : X → K}

/-- Moves preserve the finite sample and generate a connected graph on it.
Each move has a nowhere-zero scalar weight, which may depend on the point. -/
structure System (S : Finset X) (move : J → X → X) (weight : J → X → K) : Prop where
  inside : ∀ i x, x ∈ S → move i x ∈ S
  injective : ∀ i, Function.Injective (move i)
  unit : ∀ i x, x ∈ S → weight i x ≠ 0
  connected : ∀ f : X → K, (∀ i x, x ∈ S → f (move i x) = f x) →
    ∀ x ∈ S, ∀ y ∈ S, f x = f y

/-- At each step a difference divides by the weight of the move.
Only values inside the finite sample matter. -/
def Degree (S : Finset X) (move : J → X → X) (weight : J → X → K) :
    ℕ → (X → K) → Prop
  | 0, f => ∀ x ∈ S, ∀ y ∈ S, f x = f y
  | n+1, f => ∀ i, ∃ g, Degree S move weight n g ∧
      ∀ x ∈ S, f (move i x) - f x = weight i x * g x

theorem constant (c : K) (n : ℕ) : Degree S move weight n (fun _ => c) := by
  induction n generalizing c with
  | zero => exact fun _ _ _ _ => rfl
  | succ n ih => exact fun _ => ⟨_,ih 0,fun _ _ => by simp⟩

theorem Degree.add (h : Degree S move weight d p) (g : Degree S move weight d q) :
    Degree S move weight d (fun x => p x + q x) := by
  induction d generalizing p q with
  | zero =>
    simp only [Degree] at *
    intro x a y b
    rw [h x a y b,g x a y b]
  | succ n ih =>
    rw [Degree] at h g ⊢
    intro i
    obtain ⟨a,u,r⟩ := h i
    obtain ⟨b,v,t⟩ := g i
    refine ⟨_,ih u v,fun x m => ?_⟩
    rw [mul_add,← r x m,← t x m]
    ring

theorem Degree.sub (h : Degree S move weight d p) (g : Degree S move weight d q) :
    Degree S move weight d (fun x => p x - q x) := by
  induction d generalizing p q with
  | zero =>
    simp only [Degree] at *
    intro x a y b
    rw [h x a y b,g x a y b]
  | succ n ih =>
    rw [Degree] at h g ⊢
    intro i
    obtain ⟨a,u,r⟩ := h i
    obtain ⟨b,v,t⟩ := g i
    refine ⟨_,ih u v,fun x m => ?_⟩
    rw [mul_sub,← r x m,← t x m]
    ring

end Mettapedia.Combinatorics.WitnessRigidity.LocalProbe
