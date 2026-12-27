import Mettapedia.Combinatorics.WitnessRigidity.SignedSearchTree

/-!
# A local change of coordinates can expose a smaller rectangle test

The embeddings need only be injective within the sections of a legal
rectangle. All columns use the same image of its row set.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SignedSearch
open Finset
open scoped Classical

variable {X Y L J : Type*}

noncomputable section

theorem section_bound {U V : Type*} [Fintype V] {k : ℤ}
    (w : X → Y → ℤ) (A : Finset X) (B : Finset Y)
    (u : U → V → ℤ) (f : X → U) (g : Y → V)
    (hf : Set.InjOn f A) (hg : Set.InjOn g B)
    (e : ∀ x ∈ A, ∀ y ∈ B, w x y = u (f x) (g y))
    (h : ∀ C : Finset U, (∑ y, max (∑ x ∈ C, u x y) 0) ≤ k) :
    mass w A B ≤ k := by
  have eq : mass w A B = mass u (A.image f) (B.image g) := by
    unfold mass
    rw [sum_image hg]
    refine sum_congr rfl fun y hy => ?_
    rw [sum_image hf]
    exact sum_congr rfl fun x hx => e x hx y hy
  rw [eq]
  apply le_trans _ (h (A.image f))
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (B.image g)) ?_)
  · exact sum_le_sum fun _ _ => le_max_left ..
  · exact fun _ _ _ => le_max_right ..

/-- An overlap bound suffices at the cost of the negative mass, with a
sharper penalty when the overlaps avoid negative entries. -/
theorem ambiguity [Fintype X] [Fintype Y] [Fintype J] {S : L → X → Y → Prop}
    {w : X → Y → ℤ} {k : L → ℤ} (cert : Certificate S w k) (l : J → L)
    (A : J → Finset X) (B : J → Finset Y) (legal : ∀ j, Valid S (l j) (A j) (B j))
    (m : X → Y → ℤ) (cover : ∀ x y, (∑ j, if x ∈ A j ∧ y ∈ B j then (1:ℤ) else 0) = m x y)
    (lo : ∀ x y, 1 ≤ m x y) (r : X → Y → ℤ) (hi : ∀ x y, m x y ≤ r x y) :
    mass w univ univ ≤ (∑ j, k (l j)) +
      mass (fun x y => (r x y - 1) * max (-w x y) 0) univ univ := by
  have t := (count w A B m cover).le.trans (sum_le_sum fun j _ => cert _ _ _ (legal j))
  refine le_trans ?_ (add_le_add_left t _)
  unfold mass
  simp only [← sum_add_distrib]
  refine sum_le_sum fun y _ => sum_le_sum fun x _ => ?_
  have nonneg := sub_nonneg.mpr (lo x y)
  have h := mul_le_mul_of_nonneg_left (le_max_left (-w x y) 0) nonneg
  have e := mul_le_mul_of_nonneg_right (sub_le_sub_left (hi x y) 1) (le_max_right (-w x y) 0)
  linarith

end

end Mettapedia.Combinatorics.WitnessRigidity.SignedSearch
