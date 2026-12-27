import Mettapedia.Combinatorics.WitnessRigidity.BalancedCoverOdd

/-!
# The balanced pieces alone partition the nonempty sets
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BalancedCover
open Finset IntervalBoxes CubePrice
open scoped Classical

variable {U : Type*} [Fintype U] {A B : Select U}

abbrev Kept (A B : Select U) := {c : Cube U // Balanced c ∧ ∃ x, c = A x ∨ c = B x}

theorem located (h : Pair A B) (c : Kept A B) (x : U → Bool) (a : fits c.val x) :
    c.val = A x ∨ c.val = B x := by
  obtain ⟨y,e|e⟩ := c.property.2
  · rw [e] at a
    exact .inl (e.trans (h.first.stable _ _ a).symm)
  rw [e] at a
  exact .inr (e.trans (h.second.stable _ _ a).symm)

theorem merged (h : Pair A B) :
    DisjointCover any (fun c : Kept A B => c.val) := by
  have zero (c : Kept A B) : gap c.val = 0 := (balanced_iff _).mp c.property.1
  constructor
  · intro x
    rw [h.covers]
    constructor
    · rintro (a|a)
      · exact ⟨⟨A x,(balanced_iff _).mpr a,x,.inl rfl⟩,h.first.inside x⟩
      exact ⟨⟨B x,(balanced_iff _).mpr a,x,.inr rfl⟩,h.second.inside x⟩
    rintro ⟨c,a⟩
    rcases located h c x a with e|e
    · left; rw [← e,zero]
    right; rw [← e,zero]
  intro x c d a b
  apply Subtype.ext
  have g := zero c
  have j := zero d
  rcases located h c x a with e|e <;> rcases located h d x b with f|f
  · exact e.trans f.symm
  · exact False.elim (h.unique x (e ▸ g) (f ▸ j))
  · exact False.elim (h.unique x (f ▸ j) (e ▸ g))
  exact e.trans f.symm

theorem attained [DecidableEq U] {n s : ℕ} (size : Fintype.card U = 2*n+1)
    (price : 2 ≤ s) :
    ∃ d : ℕ, (d : ℤ) = integral s 0 (any (U := U)) ∧
      IsLeast {q | BlockLift.Weighted (any (U := U)) s q} d := by
  obtain ⟨a,b,h⟩ := selectors size
  exact ⟨_,(tight s (merged h) (fun c => c.property.1)).symm,
    minimum price (merged h) (fun c => c.property.1)⟩

end Mettapedia.Combinatorics.WitnessRigidity.BalancedCover
