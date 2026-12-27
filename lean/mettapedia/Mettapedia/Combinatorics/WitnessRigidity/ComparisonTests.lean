import Mettapedia.Combinatorics.WitnessRigidity.ComparisonAffine

/-!
# Three literal occurrences suffice to test a Boolean substitution
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Comparison
open Finset
open scoped Classical

variable {X Y I : Type*}

noncomputable section

abbrev Literal (I : Type*) := I × Bool

def holds (p : Literal I) (z : Cube I) := z p.1 = p.2

def probe (p q r : Literal I) (z : Cube I) : Prop :=
  holds p z ∧ (holds q z ∨ holds r z)

def passes (Q : Map X Y I) :=
  ∀ p q r, single (fun x y => probe p q r (Q x y))

def preserves (Q : Map X Y I) :=
  ∀ f : Score I, affine f → ∀ t : ℤ, single (fun x y => t ≤ f (Q x y))

def value (p : Literal I) (z : Cube I) : ℤ := if holds p z then 1 else 0

theorem affine_value (p : Literal I) : affine (value p) := by
  intro a b c d h
  have e := h p.1
  cases t : p.2 <;> simp only [value,holds,t] <;>
    cases e1 : a p.1 <;> cases e2 : b p.1 <;> cases e3 : c p.1 <;> cases e4 : d p.1 <;>
    simp [bit,e1,e2,e3,e4] at e ⊢

theorem probe_iff (p q r : Literal I) (z : Cube I) :
    probe p q r z ↔ 3 ≤ 2 * value p z + (value q z + value r z) := by
  unfold probe value
  split_ifs <;> simp_all

theorem preserves.passes {Q : Map X Y I} (h : preserves Q) : passes Q := by
  intro p q r
  simp only [probe_iff]
  exact h _ (((affine_value p).scale 2).add ((affine_value q).add (affine_value r))) 3

def touches (a b c d : Cube I) := a = c ∨ a = d ∨ b = c ∨ b = d

def squares (Q : Map X Y I) :=
  ∀ x z y w, touches (Q x y) (Q z w) (Q x w) (Q z y) ∨
    balanced (Q x y) (Q z w) (Q x w) (Q z y)

theorem squares.preserves [Fintype X] {Q : Map X Y I} (h : squares Q) :
    preserves Q := by
  intro f af t
  apply ferrers.single
  intro x z y w a b
  simp only at a b ⊢
  rcases h x z y w with (e|e|e|e)|e
  · exact Or.inl (e ▸ a)
  · exact Or.inr (e ▸ a)
  · exact Or.inl (e ▸ b)
  · exact Or.inr (e ▸ b)
  have := af _ _ _ _ e
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.Comparison
