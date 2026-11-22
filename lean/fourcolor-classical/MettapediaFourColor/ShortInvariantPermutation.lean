import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# A short invariant permutation with no one- or two-cycles is one cycle

Two disjoint orbits would each contain three distinct points. Therefore
an invariant set of at most five points supports only one orbit. This
counting law supplies short actual boundary circuits without a table.
-/
namespace FourColor.ShortInvariantPermutation

open Equiv Equiv.Perm

variable {A : Type*} [DecidableEq A] (f : Perm A)

def triple (x : A) : Finset A := {x,f x,f (f x)}

theorem triple_subset (s : Finset A) (closed : ∀ x ∈ s, f x ∈ s)
    (x : A) (member : x ∈ s) : triple f x ⊆ s := by
  intro y hy
  simp only [triple,Finset.mem_insert,Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl
  · exact member
  · exact closed x member
  · exact closed (f x) (closed x member)

theorem triple_card (s : Finset A) (noOne : ∀ x ∈ s, f x ≠ x)
    (noTwo : ∀ x ∈ s, f (f x) ≠ x) (x : A) (member : x ∈ s) :
    (triple f x).card = 3 := by
  have first := noOne x member
  have second := noTwo x member
  have last : f (f x) ≠ f x := f.injective.ne first
  simp [triple,first.symm,second.symm,last.symm]

theorem triple_same (x y : A) (member : y ∈ triple f x) : f.SameCycle x y := by
  simp only [triple,Finset.mem_insert,Finset.mem_singleton] at member
  have self : f.SameCycle x x := ⟨0,by simp⟩
  rcases member with rfl | rfl | rfl
  · exact self
  · exact self.apply_right
  · exact self.apply_right.apply_right

omit [DecidableEq A] in
theorem cycle (s : Finset A) (small : s.card ≤ 5)
    (closed : ∀ x ∈ s, f x ∈ s) (noOne : ∀ x ∈ s, f x ≠ x)
    (noTwo : ∀ x ∈ s, f (f x) ≠ x) : f.IsCycleOn (s : Set A) := by
  classical
  have image : s.image f = s := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      exact closed x hx
    · rw [Finset.card_image_of_injective _ f.injective]
  refine ⟨⟨closed,f.injective.injOn,?_⟩,?_⟩
  · intro y hy
    obtain ⟨x,hx,same⟩ := Finset.mem_image.mp (image.symm ▸ hy)
    exact ⟨x,hx,same⟩
  · intro x hx y hy
    by_contra apart
    have separate : Disjoint (triple f x) (triple f y) := by
      apply Finset.disjoint_left.mpr
      intro z left right
      exact apart ((triple_same f x z left).trans (triple_same f y z right).symm)
    have contained : triple f x ∪ triple f y ⊆ s :=
      Finset.union_subset (triple_subset f s closed x hx) (triple_subset f s closed y hy)
    have bound := Finset.card_le_card contained
    rw [Finset.card_union_of_disjoint separate,triple_card f s noOne noTwo x hx,
      triple_card f s noOne noTwo y hy] at bound
    omega

end FourColor.ShortInvariantPermutation
