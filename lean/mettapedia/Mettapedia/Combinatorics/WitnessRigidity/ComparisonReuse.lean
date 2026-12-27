import Mettapedia.Combinatorics.WitnessRigidity.ComparisonIndicators

/-!
# Arbitrary reuse of the observation and reuse of a single score
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Comparison
open Finset
open scoped Classical

variable {X Y I : Type*}

noncomputable section

/-- Every postcomposition, including operations on all shared coordinates. -/
def unrestricted (Q : Map X Y I) :=
  ∀ p : Cube I → Prop, single (fun x y => p (Q x y))

theorem unrestricted_iff [Fintype X] {Q : Map X Y I} :
    unrestricted Q ↔ ∀ x z y w, touches (Q x y) (Q z w) (Q x w) (Q z y) := by
  constructor
  · intro h x z y w
    have e := (h (fun u => Q x y = u ∨ Q z w = u)).nested x z y w
      (Or.inl rfl) (Or.inr rfl)
    unfold touches
    tauto
  intro h p
  apply ferrers.single
  intro x z y w a b
  simp only at a b ⊢
  rcases h x z y w with e|e|e|e
  · exact Or.inl (e ▸ a)
  · exact Or.inr (e ▸ a)
  · exact Or.inl (e ▸ b)
  · exact Or.inr (e ▸ b)

theorem separate.failure {Q : Map X Y I} (s : separate Q) {x z : X} {y w : Y}
    (l : x ≠ z) (r : y ≠ w) : ¬unrestricted Q := by
  intro h
  have e := (h (fun u => Q x y = u ∨ Q z w = u)).nested x z y w
    (Or.inl rfl) (Or.inr rfl)
  rcases e with (e|e)|(e|e)
  · exact r (s.1 _ e)
  · exact l (s.2 _ e.symm)
  · exact l (s.2 _ e)
  exact r (s.1 _ e.symm)

/-- A particular score may pass every threshold without being additive. -/
theorem thresholds [Fintype X] {f : X → Y → ℤ} :
    (∀ t, single (fun x y => t ≤ f x y)) ↔
      ∀ x z y w, min (f x y) (f z w) ≤ max (f x w) (f z y) := by
  constructor
  · intro h x z y w
    exact le_max_iff.mpr ((h _).nested x z y w (min_le_left _ _) (min_le_right _ _))
  intro h t
  apply ferrers.single
  intro x z y w a b
  exact le_max_iff.mp ((le_min a b).trans (h x z y w))

end

end Mettapedia.Combinatorics.WitnessRigidity.Comparison
