import Mettapedia.Combinatorics.WitnessRigidity.BooleanSliceRepeat

/-!
# Coordinates that can be interpolated throughout
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BooleanSlice
open Finset MvPolynomial
open scoped Classical

variable {V : Type*} {R : Type*} [CommRing R]

noncomputable section

variable {S T U : Set (MvPolynomial V R)} {f g : MvPolynomial V R} {n m k : ℕ}

variable [DecidableEq V] {t u : Finset V}

open SignedMarginal

variable [Fintype V] {F : Visible V}

def extend (F : Visible V) (u : Finset V) : Visible V := fun t => F (t \ u)

omit [Fintype V] in
theorem lower_extend (hf : Lower F) (u : Finset V) : Lower (extend F u) :=
  fun _ _ h ht => hf (sdiff_subset_sdiff h Subset.rfl) ht

def merge (F : Visible V) (u t : Finset V) :=
  ∑ r ∈ univ with r ∪ u = t, coefficient F r

theorem upper_merge (F : Visible V) (u s : Finset V) :
    ∑ t ∈ supersets s, merge F u t = if extend F u s then 1 else 0 := by
  let A := supersets (s \ u)
  have he (r : Finset V) : r ∈ A ↔ s ⊆ r ∪ u := by
    simp only [A,supersets,mem_filter,mem_univ,true_and]
    constructor
    · intro h i hi
      by_cases hui : i ∈ u
      · exact mem_union_right _ hui
      exact mem_union_left _ (h (mem_sdiff.mpr ⟨hi,hui⟩))
    intro h i hi
    exact (mem_union.mp (h (mem_sdiff.mp hi).1)).resolve_right (mem_sdiff.mp hi).2
  have hh (t) (ht : t ∈ supersets s) :
      merge F u t = ∑ r ∈ A with r ∪ u = t, coefficient F r := by
    unfold merge
    apply sum_congr _ (fun _ _ => rfl)
    ext r
    simp only [mem_filter,mem_univ,true_and,he]
    exact ⟨fun h => ⟨h.symm ▸ (mem_filter.mp ht).2,h⟩,And.right⟩
  have ha : ∀ r ∈ A, r ∪ u ∈ supersets s := fun r hr =>
    mem_filter.mpr ⟨mem_univ _,(he r).mp hr⟩
  rw [sum_congr rfl hh,sum_fiberwise_of_maps_to ha]
  exact upper_sum F (s \ u)

theorem coefficient_extend (F : Visible V) (u t : Finset V) :
    coefficient (extend F u) t = merge F u t := by
  rw [← inversion (merge F u) t, mobius]
  simp only [upper_merge,mul_ite,mul_one,mul_zero]

theorem mandatory (h : coefficient (extend F u) t ≠ 0) : u ⊆ t := by
  by_contra ht
  apply h
  rw [coefficient_extend,merge]
  apply sum_eq_zero
  intro r hr
  exact (ht ((mem_filter.mp hr).2 ▸ (show u ⊆ r ∪ u from subset_union_right))).elim

theorem bill_width (hf : Lower F) : bill F ≤ width F 3 := by
  have he : width F 3 = ∑ s ∈ univ with F s, 2^s.card := by
    rw [sum_subtype _ (fun s => show s ∈ univ.filter F ↔ F s by simp)]
    rfl
  rw [he,bill]
  refine sum_le_sum_of_subset ?_
  intro t ht
  exact mem_filter.mpr ⟨mem_univ _,Classical.byContradiction fun hn => (mem_filter.mp ht).2 (zero_off hf hn)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.BooleanSlice
