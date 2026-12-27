import Mettapedia.Combinatorics.WitnessRigidity.SignedSearchSection

/-!
# Charging one direction in a packing closed under reflections

An involution pairs the cells in each part. A second price list may
move mass within each pair of every other part. This leaves their
costs unchanged even when their individual cell prices change.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.MirrorPrice
open Finset
open scoped Classical

variable {I X : Type*}

noncomputable section

/-- No disjoint packing can cost more than the board at nonnegative prices. -/
theorem packing [Fintype I] (B : Finset X) (A : I → Finset X) (w : X → ℕ)
    (sub : ∀ i, A i ⊆ B) (sep : ∀ i j, i ≠ j → Disjoint (A i) (A j)) :
    ∑ i, ∑ x ∈ A i, w x ≤ ∑ x ∈ B, w x := by
  have h : (↑(univ : Finset I) : Set I).PairwiseDisjoint A := fun i _ j _ => sep i j
  rw [← sum_biUnion h]
  refine sum_le_sum_of_subset ?_
  intro x hx
  obtain ⟨i,_,e⟩ := mem_biUnion.mp hx
  exact sub i e

theorem conserve (A : Finset X) (f : X → X) (w v : X → ℕ)
    (closed : ∀ x ∈ A, f x ∈ A) (inv : ∀ x ∈ A, f (f x) = x)
    (pair : ∀ x ∈ A, w x + w (f x) = v x + v (f x)) :
    ∑ x ∈ A, w x = ∑ x ∈ A, v x := by
  have e (u : X → ℕ) : ∑ x ∈ A, u (f x) = ∑ x ∈ A, u x :=
    sum_bij' (fun x _ => f x) (fun x _ => f x) closed closed inv inv (fun _ _ => rfl)
  have h := sum_congr (rfl : A = A) pair
  rw [sum_add_distrib,sum_add_distrib,e,e] at h
  omega

/-- Only cells in the selected direction can change the total charge. -/
theorem one [Fintype I] (B : Finset X) (A : I → Finset X) (w v : X → ℕ)
    (sub : ∀ i, A i ⊆ B) (sep : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (i : I) (f : I → X → X)
    (closed : ∀ j, ∀ x ∈ A j, f j x ∈ A j)
    (inv : ∀ j, ∀ x ∈ A j, f j (f j x) = x)
    (pair : ∀ j, j ≠ i → ∀ x ∈ A j, w x + w (f j x) = v x + v (f j x)) :
    (∑ j, ∑ x ∈ A j, w x) + (∑ x ∈ A i, v x) ≤
      (∑ x ∈ B, v x) + ∑ x ∈ A i, w x := by
  have e : (∑ j ∈ univ.erase i, ∑ x ∈ A j, w x) =
      ∑ j ∈ univ.erase i, ∑ x ∈ A j, v x := by
    refine sum_congr rfl fun j hj => ?_
    exact conserve (A j) (f j) w v (closed j) (inv j) (pair j (mem_erase.mp hj).1)
  have h (u : X → ℕ) := sum_erase_add univ (fun j => ∑ x ∈ A j, u x) (mem_univ i)
  have := packing B A v sub sep
  rw [← h w,e]
  have := h v
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.MirrorPrice
